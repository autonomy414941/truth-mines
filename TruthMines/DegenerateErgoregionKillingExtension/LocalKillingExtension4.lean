module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4
public import TruthMines.DegenerateErgoregionKillingExtension.CollarTubularChart4

/-!
# Local `T`-Conditional Pseudoconvex Killing Unique Continuation and Compact Stationary Gluing

Proves the smooth (`C^∞`, non-analytic) local Killing unique continuation theorem under strict
`T`-null convexity (`IsStrictlyTNullConvexAt4`, Ionescu–Klainerman `Invent. Math.` 175 (2009)
Proposition 3.3 & `J. Amer. Math. Soc.` 26 (2013) §2.1 Proposition 2.9; Alexakis–Ionescu–Klainerman
`Comm. Math. Phys.` 299 (2010) Lemma 5.5; Radu `arXiv:2609.23872v3` Definition 2.7 & Proposition 2.8)
together with compact stationary slice gluing and `2π`-periodicity propagation (Radu Lemma 2.9).
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix Metric Set
open scoped ContDiff NNReal Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Smooth (`C^∞`) finite-dimensional ODE local flow and linear transport solver -/

/-- Quadratic Taylor remainder bound on a convex ball for a `C²` map between normed spaces. -/
private lemma norm_sub_fderiv_le_mul_sq_of_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} {R M₂ : ℝ}
    (hf : ContDiffOn ℝ 2 f (ball x₀ R))
    (hM₂ : 0 ≤ M₂)
    (hbound : ∀ z ∈ ball x₀ R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂)
    {x y : E} (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ R) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2 := by
  have hconv : Convex ℝ (ball x₀ R) := convex_ball x₀ R
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ f) (ball x₀ R) :=
    hf.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hfd_diff : DifferentiableOn ℝ (fderiv ℝ f) (ball x₀ R) :=
    hfd_cd.differentiableOn one_ne_zero
  have hlip_fderiv : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M₂ * ‖y - x‖ := by
    intro z hz
    have hz_ball : z ∈ ball x₀ R := hconv.segment_subset hx hy hz
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ f) (fun w hw => hfd_diff.differentiableAt (isOpen_ball.mem_nhds hw))
      hbound hx hz_ball
    have hzx_le : ‖z - x‖ ≤ ‖y - x‖ := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have h1 : (a • x + b • y) - x = b • (y - x) := by
        calc
          a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
          _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hzx_le hM₂)
  let g : E → F := fun z => f z - fderiv ℝ f x z
  have hg_hd : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f x) (segment ℝ x y) z := by
    intro z hz
    have hz_ball : z ∈ ball x₀ R := hconv.segment_subset hx hy hz
    have hf_d : DifferentiableAt ℝ f z :=
      (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz_ball)
    exact (hf_d.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hmvt_g := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_hd hlip_fderiv (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hgy_gx : g y - g x = f y - f x - fderiv ℝ f x (y - x) := by
    dsimp [g]; rw [map_sub]; abel
  rw [← hgy_gx]
  calc
    ‖g y - g x‖ ≤ (M₂ * ‖y - x‖) * ‖y - x‖ := hmvt_g
    _ = M₂ * ‖y - x‖ ^ 2 := by ring

/-- Symmetric-around-`0` Gronwall bound on `Ioo (-ε) ε`: if `Δ : ℝ → E` satisfies `Δ 0 = 0` and
`‖Δ'(t)‖ ≤ K * ‖Δ(t)‖ + δ` on `Ioo (-ε) ε`, then `‖Δ(t)‖ ≤ δ * ε * exp (K * ε)` on `Ioo (-ε) ε`. -/
private lemma norm_le_of_ode_zero_init_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ Δ' : ℝ → E} {K δ ε : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hΔ0 : Δ 0 = 0)
    (hderiv : ∀ t ∈ Ioo (-ε) ε, HasDerivAt Δ (Δ' t) t)
    (hbound : ∀ t ∈ Ioo (-ε) ε, ‖Δ' t‖ ≤ K * ‖Δ t‖ + δ) :
    ∀ t ∈ Ioo (-ε) ε, ‖Δ t‖ ≤ δ * ε * Real.exp (K * ε) := by
  have hgb_le : ∀ s : ℝ, 0 ≤ s → s ≤ ε →
      gronwallBound 0 K δ s ≤ δ * ε * Real.exp (K * ε) := by
    intro s hs0 hsε
    by_cases hK0 : K = 0
    · simp only [gronwallBound, hK0, ↓reduceIte, zero_add, zero_mul, Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_left hsε hδ
    · simp only [gronwallBound, hK0, ↓reduceIte, zero_mul, zero_add]
      have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      -- `(exp (K * s) - 1) / K ≤ s * exp (K * s)` via `1 + K * s * exp (K * s) ≥ exp (K * s)`
      -- From `Real.add_one_le_exp (-K * s)`: `1 - K * s ≤ exp (-K * s)`, multiply by `exp (K * s)`
      have hexp_pos : 0 < Real.exp (K * s) := Real.exp_pos _
      have h1 := Real.add_one_le_exp (-(K * s))
      have h2 : (-(K * s) + 1) * Real.exp (K * s) ≤ Real.exp (-(K * s)) * Real.exp (K * s) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have h3 : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by linarith
      have h4 : (Real.exp (K * s) - 1) / K ≤ s * Real.exp (K * s) := by
        rw [div_le_iff₀ hK_pos]
        linarith
      calc
        δ / K * (Real.exp (K * s) - 1)
          = δ * ((Real.exp (K * s) - 1) / K) := by ring
        _ ≤ δ * (s * Real.exp (K * s)) :=
          mul_le_mul_of_nonneg_left h4 hδ
        _ = (δ * s) * Real.exp (K * s) := by ring
        _ ≤ (δ * ε) * Real.exp (K * ε) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsε hδ)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsε hK))
            (le_of_lt hexp_pos) (mul_nonneg hδ (le_of_lt hε))
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · have hsub : Icc 0 t ⊆ Ioo (-ε) ε := fun u hu => ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 ht.2⟩
    have hcont : ContinuousOn Δ (Icc 0 t) :=
      HasDerivAt.continuousOn fun u hu => hderiv u (hsub hu)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont
      (fun u hu => (hderiv u (hsub ⟨hu.1, le_of_lt hu.2⟩)).hasDerivWithinAt)
      (by rw [hΔ0, norm_zero])
      (fun u hu => hbound u (hsub ⟨hu.1, le_of_lt hu.2⟩))
      t ⟨ht0, le_rfl⟩
    rw [sub_zero] at hgr
    exact hgr.trans (hgb_le t ht0 (le_of_lt ht.2))
  · let Δ_neg : ℝ → E := fun s => Δ (-s)
    let Δ'_neg : ℝ → E := fun s => -Δ' (-s)
    have hsub : Icc 0 (-t) ⊆ Ioo (-ε) ε := fun u hu => by
      have : -u ∈ Ioo (-ε) ε := ⟨by linarith [hu.2, ht.1], by linarith [hu.1]⟩
      exact ⟨by linarith [hu.1], by linarith [hu.2, ht.1]⟩
    have hneg_mem : ∀ u ∈ Icc 0 (-t), -u ∈ Ioo (-ε) ε :=
      fun u hu => ⟨by linarith [hu.2, ht.1], by linarith [hu.1]⟩
    have hderiv_neg : ∀ u ∈ Icc 0 (-t), HasDerivAt Δ_neg (Δ'_neg u) u := by
      intro u hu
      have hc := (hderiv (-u) (hneg_mem u hu)).scomp u (hasDerivAt_neg u)
      change HasDerivAt (fun s => Δ (-s)) ((-1 : ℝ) • Δ' (-u)) u at hc
      simpa [Δ_neg, Δ'_neg] using hc
    have hcont : ContinuousOn Δ_neg (Icc 0 (-t)) :=
      HasDerivAt.continuousOn hderiv_neg
    have h0_init : ‖Δ_neg 0‖ ≤ 0 := by
      dsimp [Δ_neg]; rw [neg_zero, hΔ0, norm_zero]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont
      (fun u hu => (hderiv_neg u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
      h0_init
      (fun u hu => by
        dsimp [Δ_neg, Δ'_neg]
        rw [norm_neg]
        exact hbound (-u) (hneg_mem u ⟨hu.1, le_of_lt hu.2⟩))
      (-t) ⟨by linarith, le_rfl⟩
    simp only [Δ_neg, neg_neg, sub_zero] at hgr
    exact hgr.trans (hgb_le (-t) (by linarith) (by linarith [ht.1]))

/-- Base `C⁰` / Lipschitz local flow around `x₀ ∈ U` from `IsPicardLindelof`, staying inside an
ambient `K_lip`-Lipschitz ball `ball x₀ R ⊆ U`. -/
private lemma exists_local_ode_flow_C0
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (x₀ : E) (hx₀ : x₀ ∈ U) :
    ∃ (R r ε : ℝ) (K_lip L' : ℝ≥0) (ψ : E → ℝ → E),
      0 < r ∧ r < R ∧ 0 < ε ∧
      closedBall x₀ R ⊆ U ∧
      LipschitzOnWith K_lip F (ball x₀ R) ∧
      ContinuousOn (uncurry ψ) (ball x₀ r ×ˢ Ioo (-ε) ε) ∧
      (∀ x ∈ ball x₀ r, ψ x 0 = x) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε,
        ψ x t ∈ ball x₀ R ∧ HasDerivAt (ψ x) (F (ψ x t)) t) ∧
      (∀ t ∈ Ioo (-ε) ε, LipschitzOnWith L' (fun x => ψ x t) (ball x₀ r)) := by
  have hF_cd1 : ContDiffAt ℝ 1 F x₀ := (hF.contDiffAt (hU.mem_nhds hx₀)).of_le (by simp)
  obtain ⟨K_lip, U_lip, hU_lip_nhds, hLip_U⟩ := hF_cd1.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀_pos, hball_R₀⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx₀) hU_lip_nhds)
  let R₁ : ℝ := R₀ / 2
  have hR₁_pos : 0 < R₁ := half_pos hR₀_pos
  have hcb_R₁_U : closedBall x₀ R₁ ⊆ U :=
    fun z hz => (hball_R₀ (closedBall_subset_ball (half_lt_self hR₀_pos) hz)).1
  have hLip_R₁ : LipschitzOnWith K_lip F (closedBall x₀ R₁) :=
    hLip_U.mono fun z hz => (hball_R₀ (closedBall_subset_ball (half_lt_self hR₀_pos) hz)).2
  obtain ⟨ε₀, hε₀, a, r₀, L, K_pl, hr₀, hpl_all⟩ := IsPicardLindelof.of_contDiffAt_one hF_cd1
  have hpl := hpl_all 0
  obtain ⟨ψ, hψ_ode, L', hψ_lip⟩ :=
    hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hψ_cont : ContinuousOn (uncurry ψ) (closedBall x₀ r₀ ×ˢ Icc (0 - ε₀) (0 + ε₀)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hψ_lip
    exact fun x hx => HasDerivWithinAt.continuousOn (hψ_ode x hx).2
  -- Shrink `(r, ε)` so `(x, t) ↦ ψ x t` maps `ball x₀ r ×ˢ Ioo (-ε) ε` into `ball x₀ R₁`
  have hψ00 : uncurry ψ (x₀, (0 : ℝ)) = x₀ :=
    (hψ_ode x₀ (mem_closedBall_self r₀.coe_nonneg)).1
  have hmem0 : (x₀, (0 : ℝ)) ∈ closedBall x₀ r₀ ×ˢ Icc (0 - ε₀) (0 + ε₀) :=
    ⟨mem_closedBall_self r₀.coe_nonneg, ⟨by linarith, by linarith⟩⟩
  have hcont_at : ContinuousWithinAt (uncurry ψ) (closedBall x₀ r₀ ×ˢ Icc (0 - ε₀) (0 + ε₀)) (x₀, 0) :=
    hψ_cont (x₀, 0) hmem0
  have hpre : (uncurry ψ) ⁻¹' ball x₀ R₁ ∈ 𝓝[closedBall x₀ r₀ ×ˢ Icc (0 - ε₀) (0 + ε₀)] (x₀, 0) :=
    hcont_at.preimage_mem_nhdsWithin (by rw [hψ00]; exact ball_mem_nhds x₀ hR₁_pos)
  have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := NNReal.coe_pos.mpr hr₀
  have hnhds_dom : closedBall x₀ r₀ ×ˢ Icc (0 - ε₀) (0 + ε₀) ∈ 𝓝 (x₀, (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (closedBall_mem_nhds x₀ hr₀_real)
      (Icc_mem_nhds (by linarith) (by linarith))
  have hpre_nhds : (uncurry ψ) ⁻¹' ball x₀ R₁ ∈ 𝓝 (x₀, (0 : ℝ)) := by
    rwa [nhdsWithin_eq_nhds.mpr hnhds_dom] at hpre
  obtain ⟨δ_p, hδ_p_pos, hball_p⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let r : ℝ := min (min (r₀ : ℝ) (R₁ / 2)) (δ_p / 2)
  let ε : ℝ := min (ε₀ / 2) (δ_p / 2)
  have hr_pos : 0 < r := lt_min (lt_min hr₀_real (half_pos hR₁_pos)) (half_pos hδ_p_pos)
  have hr_lt_R₁ : r < R₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hR₁_pos)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hδ_p_pos)
  have hsub_dom : ball x₀ r ×ˢ Ioo (-ε) ε ⊆ closedBall x₀ r₀ ×ˢ Icc (0 - ε₀) (0 + ε₀) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hr_le : r ≤ (r₀ : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le : ε ≤ ε₀ / 2 := min_le_left _ _
    exact ⟨ball_subset_closedBall (ball_subset_ball hr_le hx),
      ⟨by linarith [ht.1, hε₀], by linarith [ht.2, hε₀]⟩⟩
  have hmaps_R₁ : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε, ψ x t ∈ ball x₀ R₁ := by
    intro x hx t ht
    change (x, t) ∈ uncurry ψ ⁻¹' ball x₀ R₁
    apply hball_p
    rw [mem_ball, Prod.dist_eq]
    have hx_d : dist x x₀ < δ_p :=
      lt_of_lt_of_le (mem_ball.mp hx) ((min_le_right _ _).trans (le_of_lt (half_lt_self hδ_p_pos)))
    have ht_d : dist t 0 < δ_p := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hε_d : ε < δ_p := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_p_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact max_lt hx_d ht_d
  refine ⟨R₁, r, ε, K_lip, L', ψ, hr_pos, hr_lt_R₁, hε_pos, hcb_R₁_U,
    hLip_R₁.mono ball_subset_closedBall, hψ_cont.mono hsub_dom,
    fun x hx => (hψ_ode x (@hsub_dom (x, 0) ⟨hx, ⟨by linarith [hε_pos], by linarith [hε_pos]⟩⟩).1).1,
    fun x hx t ht => ⟨hmaps_R₁ x hx t ht, ?_⟩,
    fun t ht => ?_⟩
  · have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    have ht_Ioo : t ∈ Ioo (0 - ε₀) (0 + ε₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx_cb : x ∈ closedBall x₀ r₀ := (@hsub_dom (x, t) ⟨hx, ht⟩).1
    exact ((hψ_ode x hx_cb).2 t (Ioo_subset_Icc_self ht_Ioo)).hasDerivAt
      (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
  · have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    have ht_Icc : t ∈ Icc (0 - ε₀) (0 + ε₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hr_le : r ≤ (r₀ : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    exact (hψ_lip t ht_Icc).mono ((ball_subset_ball hr_le).trans ball_subset_closedBall)

/-- Positive minimum of a base threshold and finitely many positive thresholds indexed by `Fin d`. -/
private def finMinWithBase : ∀ {d : ℕ}, ℝ → (Fin d → ℝ) → ℝ
  | 0, base, _ => base
  | _ + 1, base, g => min (g 0) (finMinWithBase base (fun i => g i.succ))

private lemma finMinWithBase_pos :
    ∀ {d : ℕ} {base : ℝ} {_g : Fin d → ℝ},
      0 < base → (∀ i, 0 < _g i) → 0 < finMinWithBase base _g
  | 0, _, _, hb, _ => hb
  | _ + 1, _, _, hb, hg => lt_min (hg 0) (finMinWithBase_pos hb fun i => hg i.succ)

private lemma finMinWithBase_le_base :
    ∀ {d : ℕ} (base : ℝ) (_g : Fin d → ℝ), finMinWithBase base _g ≤ base
  | 0, _, _ => le_rfl
  | _ + 1, base, g => (min_le_right _ _).trans (finMinWithBase_le_base base (fun i => g i.succ))

private lemma finMinWithBase_le_apply :
    ∀ {d : ℕ} (base : ℝ) (_g : Fin d → ℝ) (i : Fin d), finMinWithBase base _g ≤ _g i
  | 0, _, _, i => i.elim0
  | _ + 1, base, g, i => by
      refine Fin.cases ?_ ?_ i
      · exact min_le_left _ _
      · intro j; exact (min_le_right _ _).trans (finMinWithBase_le_apply base (fun k => g k.succ) j)

/-- For every `n : ℕ`, any smooth autonomous vector field `F : E → E` on an open set `U` in a
finite-dimensional real normed space `E` admits a `C^n` local flow around every `x₀ ∈ U`. -/
private lemma exists_contDiffOn_ode_flow_nat :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {F : E → E} {U : Set E} (_hU : IsOpen U) (_hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
      (x₀ : E) (_hx₀ : x₀ ∈ U),
      ∃ (r ε : ℝ) (ψ : E → ℝ → E),
        0 < r ∧ 0 < ε ∧ ball x₀ r ⊆ U ∧
        ContDiffOn ℝ (n : ℕ) (uncurry ψ) (ball x₀ r ×ˢ Ioo (-ε) ε) ∧
        (∀ x ∈ ball x₀ r, ψ x 0 = x) ∧
        (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε,
          ψ x t ∈ U ∧ HasDerivAt (ψ x) (F (ψ x t)) t)
  | 0, E, _, _, _, F, U, hU, hF, x₀, hx₀ => by
      have : CompleteSpace E := FiniteDimensional.complete ℝ E
      obtain ⟨R, r, ε, _, _, ψ, hr, hrR, hε, hRU, _, hcont, h0, hode, _⟩ :=
        exists_local_ode_flow_C0 hU hF x₀ hx₀
      refine ⟨r, ε, ψ, hr, hε, (ball_subset_ball (le_of_lt hrR)).trans
        (ball_subset_closedBall.trans hRU), contDiffOn_zero.mpr hcont, h0, fun x hx t ht =>
        ⟨hRU (ball_subset_closedBall (hode x hx t ht).1), (hode x hx t ht).2⟩⟩
  | n + 1, E, _, _, _, F, U, hU, hF, x₀, hx₀ => by
      have : CompleteSpace E := FiniteDimensional.complete ℝ E
      have : ProperSpace E := FiniteDimensional.proper ℝ E
      obtain ⟨R, r₀, ε₀, K_lip, L', ψ, hr₀, hr₀R, hε₀, hRU, hLip_R, hψ_cont, hψ0, hψ_ode, hψ_lip⟩ :=
        exists_local_ode_flow_C0 hU hF x₀ hx₀
      -- Bounds on `‖DF‖` and `‖D²F‖` over compact `closedBall x₀ R ⊆ U`
      have hDF_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
        hF.fderiv_of_isOpen hU (by simp)
      have hD2F_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ F)) U :=
        hDF_cd.fderiv_of_isOpen hU (by simp)
      have hcb_cpt : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
      have hcb_ne : (closedBall x₀ R).Nonempty :=
        ⟨x₀, mem_closedBall_self (le_trans (le_of_lt hr₀) (le_of_lt hr₀R))⟩
      obtain ⟨z₁, hz₁, hmax₁⟩ := hcb_cpt.exists_isMaxOn hcb_ne
        ((continuous_norm.comp_continuousOn (hDF_cd.continuousOn.mono hRU)))
      obtain ⟨z₂, hz₂, hmax₂⟩ := hcb_cpt.exists_isMaxOn hcb_ne
        ((continuous_norm.comp_continuousOn (hD2F_cd.continuousOn.mono hRU)))
      let M₁ : ℝ := ‖fderiv ℝ F z₁‖
      let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ F) z₂‖
      have hM₁_nn : 0 ≤ M₁ := norm_nonneg _
      have hM₂_nn : 0 ≤ M₂ := norm_nonneg _
      have hM₁_bd : ∀ z ∈ ball x₀ R, ‖fderiv ℝ F z‖ ≤ M₁ :=
        fun z hz => isMaxOn_iff.mp hmax₁ z (ball_subset_closedBall hz)
      have hM₂_bd : ∀ z ∈ ball x₀ R, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂ :=
        fun z hz => isMaxOn_iff.mp hmax₂ z (ball_subset_closedBall hz)
      -- Variational vector field `F_var (z, w) = (F z, DF(z) w)` on `U ×ˢ Set.univ`
      let F_var : E × E → E × E := fun p => (F p.1, fderiv ℝ F p.1 p.2)
      have hU_var : IsOpen (U ×ˢ (Set.univ : Set E)) := hU.prod isOpen_univ
      have hF_var_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_var (U ×ˢ Set.univ) := by
        have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.fst : E × E → E) (U ×ˢ Set.univ) :=
          contDiff_fst.contDiffOn
        have hsnd : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.snd : E × E → E) (U ×ˢ Set.univ) :=
          contDiff_snd.contDiffOn
        have hmaps : MapsTo (Prod.fst : E × E → E) (U ×ˢ (Set.univ : Set E)) U :=
          fun _ hp => hp.1
        have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × E => F p.1) (U ×ˢ Set.univ) :=
          hF.comp hfst hmaps
        have h2_op : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × E => fderiv ℝ F p.1) (U ×ˢ Set.univ) :=
          hDF_cd.comp hfst hmaps
        have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × E => fderiv ℝ F p.1 p.2) (U ×ˢ Set.univ) :=
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).contDiff.comp_contDiffOn
            (h2_op.prodMk hsnd)).congr fun _ _ => rfl
        exact h1.prodMk h2
      -- Apply `IH` at `n` to `F_var` around `(x₀, 0)`
      obtain ⟨r_v, ε_v, ψ_var, hr_v, hε_v, hrv_sub, hψ_var_cd, hψ_var0, hψ_var_ode⟩ :=
        exists_contDiffOn_ode_flow_nat n hU_var hF_var_cd (x₀, (0 : E)) ⟨hx₀, trivial⟩
      -- Finite basis `b` of `E` and scaling factor `c > 0`
      let d := Module.finrank ℝ E
      let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
      let S_norm : ℝ := 1 + ∑ i : Fin d, ‖b i‖
      have hS_pos : 0 < S_norm := by
        have : 0 ≤ ∑ i : Fin d, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        dsimp [S_norm]; linarith
      let c : ℝ := (r_v / 4) / S_norm
      have hc_pos : 0 < c := div_pos (by positivity) hS_pos
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hcb_lt : ∀ i : Fin d, ‖c • b i‖ < r_v / 2 := by
        intro i
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
        have hi_le : ‖b i‖ < S_norm := by
          have hsum : ‖b i‖ ≤ ∑ j : Fin d, ‖b j‖ :=
            Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
          dsimp [S_norm]; linarith
        calc
          c * ‖b i‖ ≤ c * S_norm := mul_le_mul_of_nonneg_left (le_of_lt hi_le) (le_of_lt hc_pos)
          _ = r_v / 4 := div_mul_cancel₀ _ (ne_of_gt hS_pos)
          _ < r_v / 2 := by linarith
      -- Shrink `(r, ε)` so `(ψ_var (x, 0) t).1 ∈ ball x₀ R` and `(ψ_var (x, c • b i) t).1 ∈ ball x₀ R`
      have hR_pos : 0 < R := lt_trans hr₀ hr₀R
      have h_zero_nhds :
          ∃ (r_z ε_z : ℝ), 0 < r_z ∧ 0 < ε_z ∧ r_z ≤ r_v / 2 ∧ ε_z ≤ ε_v ∧
            ∀ x ∈ ball x₀ r_z, ∀ t ∈ Ioo (-ε_z) ε_z, (ψ_var (x, 0) t).1 ∈ ball x₀ R := by
        have hp0 : ((x₀, (0 : E)), (0 : ℝ)) ∈ ball (x₀, (0 : E)) r_v ×ˢ Ioo (-ε_v) ε_v :=
          ⟨mem_ball_self hr_v, ⟨by linarith, by linarith⟩⟩
        have hcont0 : ContinuousAt (fun q : (E × E) × ℝ => (uncurry ψ_var q).1)
            ((x₀, (0 : E)), 0) :=
          continuous_fst.continuousAt.comp
            (hψ_var_cd.continuousOn.continuousAt
              ((isOpen_ball.prod isOpen_Ioo).mem_nhds hp0))
        have heval0 : (uncurry ψ_var ((x₀, (0 : E)), 0)).1 = x₀ := by
          change (ψ_var (x₀, 0) 0).1 = x₀
          rw [hψ_var0 (x₀, 0) (mem_ball_self hr_v)]
        have hpre0 := hcont0.preimage_mem_nhds (by rw [heval0]; exact ball_mem_nhds x₀ hR_pos)
        obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp hpre0
        refine ⟨min (r_v / 2) (δ₀ / 2), min ε_v (δ₀ / 2),
          lt_min (half_pos hr_v) (half_pos hδ₀), lt_min hε_v (half_pos hδ₀),
          min_le_left _ _, min_le_left _ _, fun x hx t ht => ?_⟩
        have hmem_ball₀ : ((x, (0 : E)), t) ∈ ball ((x₀, (0 : E)), (0 : ℝ)) δ₀ := by
          rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
          have h1 : dist x x₀ < δ₀ :=
            lt_of_lt_of_le (mem_ball.mp hx) ((min_le_right _ _).trans (le_of_lt (half_lt_self hδ₀)))
          have h2 : dist (0 : E) 0 < δ₀ := by simpa using hδ₀
          have h3 : dist t 0 < δ₀ := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            have hεd : min ε_v (δ₀ / 2) < δ₀ :=
              lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact max_lt (max_lt h1 h2) h3
        exact hball₀ hmem_ball₀
      have h_basis_nhds :
          ∀ i : Fin d, ∃ (r_i ε_i : ℝ), 0 < r_i ∧ 0 < ε_i ∧
            ∀ x ∈ ball x₀ r_i, ∀ t ∈ Ioo (-ε_i) ε_i, (ψ_var (x, c • b i) t).1 ∈ ball x₀ R := by
        intro i
        have hbi_mem : (x₀, c • b i) ∈ ball (x₀, (0 : E)) r_v := by
          rw [mem_ball, Prod.dist_eq, dist_self]
          exact max_lt hr_v (by simpa [dist_zero_right] using (hcb_lt i).trans (half_lt_self hr_v))
        have hpi : ((x₀, c • b i), (0 : ℝ)) ∈ ball (x₀, (0 : E)) r_v ×ˢ Ioo (-ε_v) ε_v :=
          ⟨hbi_mem, ⟨by linarith, by linarith⟩⟩
        have hconti : ContinuousAt (fun q : (E × E) × ℝ => (uncurry ψ_var q).1)
            ((x₀, c • b i), 0) :=
          continuous_fst.continuousAt.comp
            (hψ_var_cd.continuousOn.continuousAt
              ((isOpen_ball.prod isOpen_Ioo).mem_nhds hpi))
        have hevali : (uncurry ψ_var ((x₀, c • b i), 0)).1 = x₀ := by
          change (ψ_var (x₀, c • b i) 0).1 = x₀
          rw [hψ_var0 (x₀, c • b i) hbi_mem]
        have hprei := hconti.preimage_mem_nhds (by rw [hevali]; exact ball_mem_nhds x₀ hR_pos)
        obtain ⟨δ_i, hδ_i, hball_i⟩ := Metric.mem_nhds_iff.mp hprei
        refine ⟨δ_i / 2, δ_i / 2, half_pos hδ_i, half_pos hδ_i, fun x hx t ht => ?_⟩
        have hmem_ball_i : ((x, c • b i), t) ∈ ball ((x₀, c • b i), (0 : ℝ)) δ_i := by
          rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
          have h1 : dist x x₀ < δ_i := lt_trans (mem_ball.mp hx) (half_lt_self hδ_i)
          have h2 : dist (c • b i) (c • b i) < δ_i := by simpa using hδ_i
          have h3 : dist t 0 < δ_i := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by linarith [ht.1, half_lt_self hδ_i], by linarith [ht.2, half_lt_self hδ_i]⟩
          exact max_lt (max_lt h1 h2) h3
        exact hball_i hmem_ball_i
      obtain ⟨r_z, ε_z, hr_z, hε_z, hrz_le, hεz_le, hzero_in_R⟩ := h_zero_nhds
      choose r_b ε_b hr_b hε_b hbasis_in_R using h_basis_nhds
      let r : ℝ := finMinWithBase (min (r₀ / 2) r_z) r_b
      let ε : ℝ := finMinWithBase (min ε₀ ε_z) ε_b
      have hr_pos : 0 < r := finMinWithBase_pos (lt_min (half_pos hr₀) hr_z) hr_b
      have hε_pos : 0 < ε := finMinWithBase_pos (lt_min hε₀ hε_z) hε_b
      have hr_le_r₀ : r ≤ r₀ / 2 :=
        (finMinWithBase_le_base _ _).trans (min_le_left _ _)
      have hr_le_rz : r ≤ r_z :=
        (finMinWithBase_le_base _ _).trans (min_le_right _ _)
      have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt hr_le_r₀ (half_lt_self hr₀)
      have hr_le_rv2 : r ≤ r_v / 2 := hr_le_rz.trans hrz_le
      have hε_le_ε₀ : ε ≤ ε₀ :=
        (finMinWithBase_le_base _ _).trans (min_le_left _ _)
      have hε_le_εz : ε ≤ ε_z :=
        (finMinWithBase_le_base _ _).trans (min_le_right _ _)
      have hε_le_εv : ε ≤ ε_v := hε_le_εz.trans hεz_le
      -- First component of `ψ_var (x, v)` agrees with `ψ x` whenever its first component stays in `ball x₀ R`
      have hψ_var_fst_eq :
          ∀ x ∈ ball x₀ r, ∀ v : E, ‖v‖ < r_v / 2 →
            (∀ t ∈ Ioo (-ε) ε, (ψ_var (x, v) t).1 ∈ ball x₀ R) →
            ∀ t ∈ Ioo (-ε) ε, (ψ_var (x, v) t).1 = ψ x t := by
        intro x hx v hv h_in_R t ht
        have hxv_mem : (x, v) ∈ ball (x₀, (0 : E)) r_v := by
          rw [mem_ball, Prod.dist_eq]
          exact max_lt (lt_of_lt_of_le (mem_ball.mp hx) (hr_le_rv2.trans (le_of_lt (half_lt_self hr_v))))
            (by simpa [dist_zero_right] using hv.trans (half_lt_self hr_v))
        have hx_r₀ : x ∈ ball x₀ r₀ := ball_subset_ball (le_of_lt hr_lt_r₀) hx
        refine ODE_solution_unique_of_mem_Ioo
          (v := fun _ : ℝ => F) (s := fun _ : ℝ => ball x₀ R) (K := K_lip)
          (t₀ := 0) (fun _ _ => hLip_R) ⟨by linarith, by linarith⟩
          (fun u hu => ⟨?_, h_in_R u hu⟩)
          (fun u hu =>
            let h := hψ_ode x hx_r₀ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨h.2, h.1⟩)
          (by rw [hψ_var0 (x, v) hxv_mem, hψ0 x hx_r₀]) ht
        have hu_v : u ∈ Ioo (-ε_v) ε_v := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hode_u := (hψ_var_ode (x, v) hxv_mem u hu_v).2
        have hcomp_u := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt u hode_u
        exact hcomp_u
      -- Hence `uncurry ψ` is `ContDiffOn ℝ n` on `ball x₀ r ×ˢ Ioo (-ε) ε`
      have hψ_cd_n : ContDiffOn ℝ (n : ℕ) (uncurry ψ) (ball x₀ r ×ˢ Ioo (-ε) ε) := by
        have hin_cd : ContDiffOn ℝ (n : ℕ)
            (fun p : E × ℝ => ((p.1, (0 : E)), p.2)) (ball x₀ r ×ˢ Ioo (-ε) ε) :=
          (contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd
        have hin_maps : MapsTo (fun p : E × ℝ => ((p.1, (0 : E)), p.2))
            (ball x₀ r ×ˢ Ioo (-ε) ε) (ball (x₀, (0 : E)) r_v ×ˢ Ioo (-ε_v) ε_v) := by
          rintro ⟨x, t⟩ ⟨hx, ht⟩
          refine ⟨?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
          rw [mem_ball, Prod.dist_eq, dist_self]
          exact max_lt (lt_of_lt_of_le (mem_ball.mp hx) (hr_le_rv2.trans (le_of_lt (half_lt_self hr_v)))) hr_v
        have hcomp := (contDiff_fst.contDiffOn.comp
          (hψ_var_cd.comp hin_cd hin_maps) (mapsTo_univ _ _))
        refine hcomp.congr fun p hp => ?_
        exact (hψ_var_fst_eq p.1 hp.1 0 (by simpa using half_pos hr_v)
          (fun u hu => hzero_in_R p.1 (ball_subset_ball hr_le_rz hp.1)
            u ⟨by linarith [hu.1], by linarith [hu.2]⟩) p.2 hp.2).symm
      -- Candidate partial derivative wrt `x`: `L_x x t : E →L[ℝ] E`
      let coordCLM : Fin d → (E →L[ℝ] ℝ) := fun i => (b.coord i).toContinuousLinearMap
      let L_x : E → ℝ → (E →L[ℝ] E) := fun x t =>
        ∑ i : Fin d, (coordCLM i).smulRight (c⁻¹ • (ψ_var (x, c • b i) t).2)
      let Dψ : E × ℝ → (E × ℝ →L[ℝ] E) := fun p =>
        (L_x p.1 p.2).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (F (ψ p.1 p.2))).comp
          (ContinuousLinearMap.snd ℝ E ℝ)
      -- Smoothness `ContDiffOn ℝ n Dψ` on `Ω_loc := ball x₀ r ×ˢ Ioo (-ε) ε`
      let Ω_loc : Set (E × ℝ) := ball x₀ r ×ˢ Ioo (-ε) ε
      have hΩ_open : IsOpen Ω_loc := isOpen_ball.prod isOpen_Ioo
      have hDψ_cd_n : ContDiffOn ℝ (n : ℕ) Dψ Ω_loc := by
        have hLx_cd : ContDiffOn ℝ (n : ℕ) (fun p : E × ℝ => L_x p.1 p.2) Ω_loc := by
          refine ContDiffOn.sum fun i _ => ?_
          have hin_i : ContDiffOn ℝ (n : ℕ)
              (fun p : E × ℝ => ((p.1, c • b i), p.2)) Ω_loc :=
            (contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd
          have hmaps_i : MapsTo (fun p : E × ℝ => ((p.1, c • b i), p.2))
              Ω_loc (ball (x₀, (0 : E)) r_v ×ˢ Ioo (-ε_v) ε_v) := by
            rintro ⟨x, t⟩ ⟨hx, ht⟩
            refine ⟨?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
            rw [mem_ball, Prod.dist_eq]
            exact max_lt
              (lt_of_lt_of_le (mem_ball.mp hx) (hr_le_rv2.trans (le_of_lt (half_lt_self hr_v))))
              (by simpa [dist_zero_right] using (hcb_lt i).trans (half_lt_self hr_v))
          have hsnd_i : ContDiffOn ℝ (n : ℕ)
              (fun p : E × ℝ => c⁻¹ • (ψ_var (p.1, c • b i) p.2).2) Ω_loc :=
            contDiffOn_const.smul
              (contDiff_snd.contDiffOn.comp (hψ_var_cd.comp hin_i hmaps_i) (mapsTo_univ _ _))
          exact (ContinuousLinearMap.smulRightL ℝ E E (coordCLM i)).contDiff.comp_contDiffOn hsnd_i
        have hcomp_fst : ContDiffOn ℝ (n : ℕ)
            (fun p : E × ℝ => (L_x p.1 p.2).comp (ContinuousLinearMap.fst ℝ E ℝ)) Ω_loc :=
          ((ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip
            (ContinuousLinearMap.fst ℝ E ℝ)).contDiff.comp_contDiffOn hLx_cd
        have hFψ_cd : ContDiffOn ℝ (n : ℕ) (fun p : E × ℝ => F (ψ p.1 p.2)) Ω_loc :=
          (hF.of_le (by simp)).comp hψ_cd_n fun p hp =>
            hRU (ball_subset_closedBall
              (hψ_ode p.1 (ball_subset_ball (le_of_lt hr_lt_r₀) hp.1)
                p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).1)
        have hsmul_id : ContDiffOn ℝ (n : ℕ)
            (fun p : E × ℝ => (ContinuousLinearMap.id ℝ ℝ).smulRight (F (ψ p.1 p.2))) Ω_loc :=
          (ContinuousLinearMap.smulRightL ℝ ℝ E
            (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn hFψ_cd
        have hcomp_snd : ContDiffOn ℝ (n : ℕ)
            (fun p : E × ℝ =>
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (F (ψ p.1 p.2))).comp
                (ContinuousLinearMap.snd ℝ E ℝ)) Ω_loc :=
          ((ContinuousLinearMap.compL ℝ (E × ℝ) ℝ E).flip
            (ContinuousLinearMap.snd ℝ E ℝ)).contDiff.comp_contDiffOn hsmul_id
        exact hcomp_fst.add hcomp_snd
      -- Variational ODE solved by `t ↦ L_x x t v` for every `x ∈ ball x₀ r` and `v : E`
      have hLx_zero : ∀ x ∈ ball x₀ r, ∀ v : E, L_x x 0 v = v := by
        intro x hx v
        dsimp [L_x, coordCLM]
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
        have hsum_b : ∑ i : Fin d, (b.coord i v) • b i = v := b.sum_repr v
        conv_rhs => rw [← hsum_b]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmem_i : (x, c • b i) ∈ ball (x₀, (0 : E)) r_v := by
          rw [mem_ball, Prod.dist_eq]
          exact max_lt
            (lt_of_lt_of_le (mem_ball.mp hx) (hr_le_rv2.trans (le_of_lt (half_lt_self hr_v))))
            (by simpa [dist_zero_right] using (hcb_lt i).trans (half_lt_self hr_v))
        rw [hψ_var0 (x, c • b i) hmem_i, inv_smul_smul₀ hc_ne]
        rfl
      have hLx_ode : ∀ x ∈ ball x₀ r, ∀ v : E, ∀ u ∈ Ioo (-ε) ε,
          HasDerivAt (fun t => L_x x t v) (fderiv ℝ F (ψ x u) (L_x x u v)) u := by
        intro x hx v u hu
        have heq_fn : (fun t => L_x x t v) =
            fun t => ∑ i : Fin d, (b.coord i v * c⁻¹) • (ψ_var (x, c • b i) t).2 := by
          ext t
          dsimp [L_x, coordCLM]
          simp only [FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, smul_smul]
          rfl
        have hval_eq : fderiv ℝ F (ψ x u) (L_x x u v) =
            ∑ i : Fin d, (b.coord i v * c⁻¹) • fderiv ℝ F (ψ x u) (ψ_var (x, c • b i) u).2 := by
          have hlx : L_x x u v = ∑ i : Fin d, (b.coord i v * c⁻¹) • (ψ_var (x, c • b i) u).2 :=
            congr_fun heq_fn u
          rw [hlx, map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
        rw [heq_fn, hval_eq]
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hmem_i : (x, c • b i) ∈ ball (x₀, (0 : E)) r_v := by
          rw [mem_ball, Prod.dist_eq]
          exact max_lt
            (lt_of_lt_of_le (mem_ball.mp hx) (hr_le_rv2.trans (le_of_lt (half_lt_self hr_v))))
            (by simpa [dist_zero_right] using (hcb_lt i).trans (half_lt_self hr_v))
        have hu_v : u ∈ Ioo (-ε_v) ε_v := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hode_i := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt u
          (hψ_var_ode (x, c • b i) hmem_i u hu_v).2
        have hfst_i : (ψ_var (x, c • b i) u).1 = ψ x u :=
          hψ_var_fst_eq x hx (c • b i) (hcb_lt i)
            (fun s hs => hbasis_in_R i x
              (ball_subset_ball (finMinWithBase_le_apply _ _ i) hx)
              s ⟨by linarith [hs.1, finMinWithBase_le_apply (min ε₀ ε_z) ε_b i],
                 by linarith [hs.2, finMinWithBase_le_apply (min ε₀ ε_z) ε_b i]⟩) u hu
        dsimp [F_var] at hode_i
        rw [hfst_i] at hode_i
        exact hode_i.const_smul (b.coord i v * c⁻¹)
      -- Fréchet differentiability `HasFDerivAt (uncurry ψ) (Dψ p) p` at every `p ∈ Ω_loc`
      have hψ_hasFDeriv : ∀ p ∈ Ω_loc, HasFDerivAt (uncurry ψ) (Dψ p) p := by
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro η hη
        have hF_at : ContinuousAt F (uncurry ψ (x, t)) :=
          hF.continuousOn.continuousAt
            (hU.mem_nhds (hRU (ball_subset_closedBall
              (hψ_ode x (ball_subset_ball (le_of_lt hr_lt_r₀) hx)
                t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)))
        have hψ_at : ContinuousAt (uncurry ψ) (x, t) :=
          hψ_cd_n.continuousOn.continuousAt (hΩ_open.mem_nhds ⟨hx, ht⟩)
        have hFψ_contAt : ContinuousAt (F ∘ uncurry ψ) (x, t) :=
          ContinuousAt.comp (g := F) (f := uncurry ψ) hF_at hψ_at
        have hball_η : {q : E × ℝ | ‖F (ψ q.1 q.2) - F (ψ x t)‖ ≤ η / 2} ∈ 𝓝 (x, t) := by
          refine Filter.mem_of_superset
            (hFψ_contAt.preimage_mem_nhds (closedBall_mem_nhds (F (ψ x t)) (half_pos hη))) ?_
          intro q hq
          simpa [Function.uncurry, mem_closedBall, dist_eq_norm] using hq
        obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
          Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ_open.mem_nhds ⟨hx, ht⟩) hball_η)
        let C_quad : ℝ := M₂ * (L' : ℝ) ^ 2 * ε * Real.exp (M₁ * ε)
        have hCq_nn : 0 ≤ C_quad := by positivity
        let δ₂ : ℝ := (η / 2) / (C_quad + 1)
        have hδ₂_pos : 0 < δ₂ := div_pos (half_pos hη) (by linarith)
        filter_upwards [Metric.ball_mem_nhds (0 : E × ℝ) (lt_min hδ₁ hδ₂_pos)] with h hh
        have hh_norm : ‖h‖ < min δ₁ δ₂ := by simpa [mem_ball, dist_zero_right] using hh
        have hh_δ₁ : ‖h‖ < δ₁ := lt_of_lt_of_le hh_norm (min_le_left _ _)
        have hh_δ₂ : ‖h‖ < δ₂ := lt_of_lt_of_le hh_norm (min_le_right _ _)
        let x' : E := x + h.1
        let t' : ℝ := t + h.2
        have hx't'_mem : (x', t') ∈ Ω_loc := by
          refine (hδ₁_sub ?_).1
          rw [mem_ball, Prod.dist_eq]
          have h1 : dist x' x ≤ ‖h‖ := by
            simpa [x', dist_eq_norm] using norm_fst_le h
          have h2 : dist t' t ≤ ‖h‖ := by
            simpa [t', dist_eq_norm] using norm_snd_le h
          exact max_lt (lt_of_le_of_lt h1 hh_δ₁) (lt_of_le_of_lt h2 hh_δ₁)
        have hx'_r : x' ∈ ball x₀ r := hx't'_mem.1
        have hx_r₀ : x ∈ ball x₀ r₀ := ball_subset_ball (le_of_lt hr_lt_r₀) hx
        have hx'_r₀ : x' ∈ ball x₀ r₀ := ball_subset_ball (le_of_lt hr_lt_r₀) hx'_r
        -- Term 1
        have hterm1 : ‖ψ x' t' - ψ x' t - h.2 • F (ψ x t)‖ ≤ (η / 2) * ‖h‖ := by
          let g_t : ℝ → E := fun u => ψ x' u - u • F (ψ x t)
          have hu_in_δ₁ : ∀ u ∈ Icc (min t t') (max t t'), dist (x', u) (x, t) < δ₁ := by
            intro u hu
            rw [Prod.dist_eq]
            have h1 : dist x' x ≤ ‖h‖ := by simpa [x', dist_eq_norm] using norm_fst_le h
            have h2 : dist u t ≤ |h.2| := by
              rw [Real.dist_eq]
              rcases le_total t t' with htt' | htt'
              · rw [min_eq_left htt', max_eq_right htt'] at hu
                rw [abs_le]
                have h2pos : 0 ≤ h.2 := by dsimp [t'] at htt'; linarith
                rw [abs_of_nonneg h2pos]
                exact ⟨by linarith [hu.1], by dsimp [t'] at hu; linarith [hu.2]⟩
              · rw [min_eq_right htt', max_eq_left htt'] at hu
                rw [abs_le]
                have h2neg : h.2 ≤ 0 := by dsimp [t'] at htt'; linarith
                rw [abs_of_nonpos h2neg]
                exact ⟨by dsimp [t'] at hu; linarith [hu.1], by linarith [hu.2]⟩
            have h2' : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
            exact max_lt (lt_of_le_of_lt h1 hh_δ₁) (lt_of_le_of_lt (h2.trans h2') hh_δ₁)
          have hg_hd : ∀ u ∈ Icc (min t t') (max t t'),
              HasDerivWithinAt g_t (F (ψ x' u) - F (ψ x t)) (Icc (min t t') (max t t')) u := by
            intro u hu
            have hu_Ω : (x', u) ∈ Ω_loc := (hδ₁_sub (hu_in_δ₁ u hu)).1
            have hu_ε₀ : u ∈ Ioo (-ε₀) ε₀ :=
              ⟨by linarith [hu_Ω.2.1], by linarith [hu_Ω.2.2]⟩
            have hd1 := (hψ_ode x' hx'_r₀ u hu_ε₀).2
            have hd2 : HasDerivAt (fun s : ℝ => s • F (ψ x t)) (F (ψ x t)) u := by
              simpa using (hasDerivAt_id u).smul_const (F (ψ x t))
            exact (hd1.sub hd2).hasDerivWithinAt
          have hg_bd : ∀ u ∈ Icc (min t t') (max t t'), ‖F (ψ x' u) - F (ψ x t)‖ ≤ η / 2 :=
            fun u hu => (hδ₁_sub (hu_in_δ₁ u hu)).2
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            hg_hd hg_bd (convex_Icc _ _)
            ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
          have hdiff_eq : g_t t' - g_t t = ψ x' t' - ψ x' t - h.2 • F (ψ x t) := by
            dsimp [g_t, t']
            rw [add_smul]
            abel
          rw [← hdiff_eq]
          have ht'_sub : ‖t' - t‖ ≤ ‖h‖ := by
            simpa [t', Real.norm_eq_abs] using norm_snd_le h
          exact hmvt.trans (mul_le_mul_of_nonneg_left ht'_sub (le_of_lt (half_pos hη)))
        -- Term 2
        have hterm2 : ‖ψ x' t - ψ x t - L_x x t h.1‖ ≤ (η / 2) * ‖h‖ := by
          let Δ : ℝ → E := fun u => ψ x' u - ψ x u - L_x x u h.1
          let Δ' : ℝ → E := fun u => F (ψ x' u) - F (ψ x u) - fderiv ℝ F (ψ x u) (L_x x u h.1)
          have hΔ0 : Δ 0 = 0 := by
            dsimp [Δ, x']
            rw [hψ0 (x + h.1) hx'_r₀, hψ0 x hx_r₀, hLx_zero x hx h.1]
            abel
          have hΔ_deriv : ∀ u ∈ Ioo (-ε) ε, HasDerivAt Δ (Δ' u) u := by
            intro u hu
            have hu_ε₀ : u ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
            exact (((hψ_ode x' hx'_r₀ u hu_ε₀).2.sub
              (hψ_ode x hx_r₀ u hu_ε₀).2).sub (hLx_ode x hx h.1 u hu))
          have hΔ_bd : ∀ u ∈ Ioo (-ε) ε,
              ‖Δ' u‖ ≤ M₁ * ‖Δ u‖ + M₂ * ((L' : ℝ) * ‖h.1‖) ^ 2 := by
            intro u hu
            have hu_ε₀ : u ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have h1_in : ψ x u ∈ ball x₀ R := (hψ_ode x hx_r₀ u hu_ε₀).1
            have h2_in : ψ x' u ∈ ball x₀ R := (hψ_ode x' hx'_r₀ u hu_ε₀).1
            have hsplit : Δ' u =
                (F (ψ x' u) - F (ψ x u) - fderiv ℝ F (ψ x u) (ψ x' u - ψ x u)) +
                fderiv ℝ F (ψ x u) (Δ u) := by
              dsimp [Δ', Δ]
              have hlin_sub :
                  fderiv ℝ F (ψ x u) (ψ x' u - ψ x u - L_x x u h.1) =
                    fderiv ℝ F (ψ x u) (ψ x' u - ψ x u) - fderiv ℝ F (ψ x u) (L_x x u h.1) :=
                map_sub (fderiv ℝ F (ψ x u)) (ψ x' u - ψ x u) (L_x x u h.1)
              rw [hlin_sub]
              abel
            rw [hsplit]
            have hF_cd2 : ContDiffOn ℝ 2 F (ball x₀ R) :=
              (hF.mono (ball_subset_closedBall.trans hRU)).of_le (by simp)
            have hquad := norm_sub_fderiv_le_mul_sq_of_bound hF_cd2 hM₂_nn hM₂_bd h1_in h2_in
            have hlip_u : ‖ψ x' u - ψ x u‖ ≤ (L' : ℝ) * ‖h.1‖ := by
              have hl := (hψ_lip u hu_ε₀).norm_sub_le hx'_r₀ hx_r₀
              have hxx' : x' - x = h.1 := by dsimp [x']; abel
              rwa [hxx'] at hl
            have hsq_le : ‖ψ x' u - ψ x u‖ ^ 2 ≤ ((L' : ℝ) * ‖h.1‖) ^ 2 := by
              nlinarith [hlip_u, norm_nonneg (ψ x' u - ψ x u)]
            have hlin_le : ‖fderiv ℝ F (ψ x u) (Δ u)‖ ≤ M₁ * ‖Δ u‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hM₁_bd (ψ x u) h1_in) (norm_nonneg _))
            calc
              ‖(F (ψ x' u) - F (ψ x u) - fderiv ℝ F (ψ x u) (ψ x' u - ψ x u)) +
                  fderiv ℝ F (ψ x u) (Δ u)‖
                ≤ ‖F (ψ x' u) - F (ψ x u) - fderiv ℝ F (ψ x u) (ψ x' u - ψ x u)‖ +
                  ‖fderiv ℝ F (ψ x u) (Δ u)‖ := norm_add_le _ _
              _ ≤ M₂ * ((L' : ℝ) * ‖h.1‖) ^ 2 + M₁ * ‖Δ u‖ :=
                  add_le_add (hquad.trans (mul_le_mul_of_nonneg_left hsq_le hM₂_nn)) hlin_le
              _ = M₁ * ‖Δ u‖ + M₂ * ((L' : ℝ) * ‖h.1‖) ^ 2 := by ring
          have hgr_t := norm_le_of_ode_zero_init_Ioo hM₁_nn (by positivity) hε_pos
            hΔ0 hΔ_deriv hΔ_bd t ht
          have hh1_le : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
          have hh1_sq : ‖h.1‖ ^ 2 ≤ ‖h‖ * ‖h‖ := by
            nlinarith [hh1_le, norm_nonneg h.1]
          have hCq_le : C_quad * ‖h‖ ≤ η / 2 := by
            calc
              C_quad * ‖h‖ ≤ (C_quad + 1) * δ₂ := by
                refine mul_le_mul (by linarith) (le_of_lt hh_δ₂) (norm_nonneg h) (by linarith)
              _ = η / 2 := mul_div_cancel₀ _ (by linarith)
          calc
            ‖ψ x' t - ψ x t - L_x x t h.1‖ = ‖Δ t‖ := rfl
            _ ≤ M₂ * ((L' : ℝ) * ‖h.1‖) ^ 2 * ε * Real.exp (M₁ * ε) := hgr_t
            _ = C_quad * ‖h.1‖ ^ 2 := by dsimp [C_quad]; ring
            _ ≤ C_quad * (‖h‖ * ‖h‖) := mul_le_mul_of_nonneg_left hh1_sq hCq_nn
            _ = (C_quad * ‖h‖) * ‖h‖ := by ring
            _ ≤ (η / 2) * ‖h‖ := mul_le_mul_of_nonneg_right hCq_le (norm_nonneg h)
        -- Combine Term 1 + Term 2
        have htot_eq :
            uncurry ψ ((x, t) + h) - uncurry ψ (x, t) - Dψ (x, t) h =
              (ψ x' t' - ψ x' t - h.2 • F (ψ x t)) +
              (ψ x' t - ψ x t - L_x x t h.1) := by
          change ψ x' t' - ψ x t - (L_x x t h.1 + h.2 • F (ψ x t)) = _
          abel
        rw [htot_eq]
        calc
          ‖(ψ x' t' - ψ x' t - h.2 • F (ψ x t)) + (ψ x' t - ψ x t - L_x x t h.1)‖
            ≤ ‖ψ x' t' - ψ x' t - h.2 • F (ψ x t)‖ + ‖ψ x' t - ψ x t - L_x x t h.1‖ :=
              norm_add_le _ _
          _ ≤ (η / 2) * ‖h‖ + (η / 2) * ‖h‖ := add_le_add hterm1 hterm2
          _ = η * ‖h‖ := by ring
      -- Upgrade `ContDiffOn ℝ n Dψ` to `ContDiffOn ℝ (n + 1) (uncurry ψ)`
      have hψ_diffOn : DifferentiableOn ℝ (uncurry ψ) Ω_loc :=
        fun p hp => (hψ_hasFDeriv p hp).differentiableAt.differentiableWithinAt
      have hfderiv_eq : ∀ p ∈ Ω_loc, fderiv ℝ (uncurry ψ) p = Dψ p :=
        fun p hp => (hψ_hasFDeriv p hp).fderiv
      have hψ_cd_succ : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (uncurry ψ) Ω_loc := by
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
            contDiffOn_succ_iff_fderiv_of_isOpen hΩ_open]
        refine ⟨hψ_diffOn, ?_, hDψ_cd_n.congr fun p hp => hfderiv_eq p hp⟩
        intro h_top
        exact absurd h_top (by simp)
      refine ⟨r, ε, ψ, hr_pos, hε_pos,
        (ball_subset_ball (le_of_lt (lt_trans hr_lt_r₀ hr₀R))).trans
          (ball_subset_closedBall.trans hRU),
        hψ_cd_succ, fun x hx => hψ0 x (ball_subset_ball (le_of_lt hr_lt_r₀) hx),
        fun x hx t ht => ?_⟩
      have h := hψ_ode x (ball_subset_ball (le_of_lt hr_lt_r₀) hx)
        t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨hRU (ball_subset_closedBall h.1), h.2⟩

/-- **Smooth (`C^∞`) Local Autonomous ODE Flow Theorem**: for any smooth vector field `F : E → E`
on an open domain `U` in a finite-dimensional real normed space `E` and any `x₀ ∈ U`, there exist
`r > 0`, `ε > 0`, and a `C^∞` flow `ψ : E → ℝ → E` on `ball x₀ r ×ˢ Ioo (-ε) ε` solving
`ψ x 0 = x` and `∂_t (ψ x t) = F (ψ x t)`. -/
theorem exists_smooth_ode_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (x₀ : E) (hx₀ : x₀ ∈ U) :
    ∃ (r ε : ℝ) (ψ : E → ℝ → E),
      0 < r ∧ 0 < ε ∧ ball x₀ r ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ) (ball x₀ r ×ˢ Ioo (-ε) ε) ∧
      (∀ x ∈ ball x₀ r, ψ x 0 = x) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε,
        ψ x t ∈ U ∧ HasDerivAt (ψ x) (F (ψ x t)) t) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, r₀, ε₀, K_lip, _, ψ, hr₀, hr₀R, hε₀, hRU, hLip_R, hψ_cont, hψ0, hψ_ode, _⟩ :=
    exists_local_ode_flow_C0 hU hF x₀ hx₀
  let Ω₀ : Set (E × ℝ) := ball x₀ r₀ ×ˢ Ioo (-ε₀) ε₀
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.prod isOpen_Ioo
  refine ⟨r₀, ε₀, ψ, hr₀, hε₀,
    (ball_subset_ball (le_of_lt hr₀R)).trans (ball_subset_closedBall.trans hRU),
    contDiffOn_infty.mpr fun n => ?_, hψ0,
    fun x hx t ht =>
      ⟨hRU (ball_subset_closedBall (hψ_ode x hx t ht).1), (hψ_ode x hx t ht).2⟩⟩
  -- Prove `ContDiffAt ℝ n (uncurry ψ) (x₁, t₁)` at every `(x₁, t₁) ∈ Ω₀` via `N`-step semigroup
  intro p₁ hp₁
  rcases p₁ with ⟨x₁, t₁⟩
  rcases hp₁ with ⟨hx₁, ht₁⟩
  suffices h_at : ContDiffAt ℝ (n : ℕ) (uncurry ψ) (x₁, t₁) from h_at.contDiffWithinAt
  -- For every `z ∈ ball x₀ R`, pick a `C^n` local flow around `z` staying inside `ball x₀ R`
  have h_loc_n : ∀ z ∈ ball x₀ R,
      ∃ (r_z ε_z : ℝ) (φ_z : E → ℝ → E),
        0 < r_z ∧ 0 < ε_z ∧
        ContDiffOn ℝ (n : ℕ) (uncurry φ_z) (ball z r_z ×ˢ Ioo (-ε_z) ε_z) ∧
        (∀ y ∈ ball z r_z, φ_z y 0 = y) ∧
        (∀ y ∈ ball z r_z, ∀ τ ∈ Ioo (-ε_z) ε_z,
          φ_z y τ ∈ ball x₀ R ∧ HasDerivAt (φ_z y) (F (φ_z y τ)) τ) := by
    intro z hz
    have hF_R : ContDiffOn ℝ (⊤ : ℕ∞) F (ball x₀ R) :=
      hF.mono (ball_subset_closedBall.trans hRU)
    exact exists_contDiffOn_ode_flow_nat n isOpen_ball hF_R z hz |>.imp fun r_z h1 =>
      h1.imp fun ε_z h2 => h2.imp fun φ_z h3 =>
        ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩
  choose! r_z ε_z φ_z hr_z hε_z hφ_cd hφ0 hφ_ode using h_loc_n
  -- Compact trajectory `K_tr := (ψ x₁) '' Icc (-|t₁|) |t₁| ⊆ ball x₀ R`
  have ht₁_abs : |t₁| < ε₀ := abs_lt.mpr ht₁
  have hIcc_sub : Icc (-|t₁|) |t₁| ⊆ Ioo (-ε₀) ε₀ :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let K_tr : Set E := (ψ x₁) '' Icc (-|t₁|) |t₁|
  have hK_cpt : IsCompact K_tr :=
    isCompact_Icc.image_of_continuousOn
      (HasDerivAt.continuousOn fun s hs => (hψ_ode x₁ hx₁ s (hIcc_sub hs)).2)
  have hK_sub_R : K_tr ⊆ ball x₀ R := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hψ_ode x₁ hx₁ s (hIcc_sub hs)).1
  obtain ⟨S_fin, hS_cov⟩ :=
    hK_cpt.elim_finite_subcover (fun q : K_tr => ball (q : E) (r_z (q : E) / 2))
      (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩,
        mem_ball_self (half_pos (hr_z x (hK_sub_R hx)))⟩)
  -- Positive step bound `ε_min := S_fin.fold min ε₀ (fun q => ε_z q)`
  let ε_min : ℝ := S_fin.fold min ε₀ (fun q : K_tr => ε_z (q : E))
  have hε_min_pos : 0 < ε_min := by
    dsimp [ε_min]
    rw [Finset.lt_fold_min]
    exact ⟨hε₀, fun q _ => hε_z (q : E) (hK_sub_R q.2)⟩
  have hε_min_le : ∀ q ∈ S_fin, ε_min ≤ ε_z (q : E) := by
    intro q hq
    by_contra hlt
    have h1 : ε_z (q : E) < ε_min := lt_of_not_ge hlt
    dsimp [ε_min] at h1
    rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ (h1.2 q hq)
  -- Choose step count `N ≥ 1` with `|t₁| / N < ε_min / 2`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t₁| / (ε_min / 2))
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hstep_lt : |t₁| / (N : ℝ) < ε_min / 2 := by
    have h1 : |t₁| / (ε_min / 2) < (N : ℝ) :=
      lt_trans hN₀ (by dsimp [N]; push_cast; linarith)
    rw [div_lt_iff₀ (half_pos hε_min_pos)] at h1
    rw [div_lt_iff₀ hN_pos]
    linarith
  -- For each `k < N`, pick a cover center `z_k ∈ S_fin` containing `ψ x₁ (k * (t₁ / N))`
  have hyk_in_K : ∀ k : ℕ, k ≤ N → ψ x₁ ((k : ℝ) * (t₁ / (N : ℝ))) ∈ K_tr := by
    intro k hk
    refine ⟨(k : ℝ) * (t₁ / (N : ℝ)), ?_, rfl⟩
    rw [Set.mem_Icc, ← abs_le]
    have hkN : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    calc
      |(k : ℝ) * (t₁ / (N : ℝ))| = ((k : ℝ) / (N : ℝ)) * |t₁| := by
        rw [show (k : ℝ) * (t₁ / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) * t₁ by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 1 * |t₁| := mul_le_mul_of_nonneg_right hkN (abs_nonneg t₁)
      _ = |t₁| := one_mul _
  have hex_center : ∀ k : ℕ, k < N →
      ∃ q ∈ S_fin, ψ x₁ ((k : ℝ) * (t₁ / (N : ℝ))) ∈ ball (q : E) (r_z (q : E)) := by
    intro k hk
    have hmem := hS_cov (hyk_in_K k (le_of_lt hk))
    rw [mem_iUnion₂] at hmem
    rcases hmem with ⟨q, hqS, hq_ball⟩
    exact ⟨q, hqS, ball_subset_ball (le_of_lt (half_lt_self (hr_z (q : E) (hK_sub_R q.2)))) hq_ball⟩
  -- Prove by induction on `k ≤ N` that `(x, t) ↦ ψ x (k * (t / N))` is `ContDiffAt ℝ n` at `(x₁, t₁)`
  have hind : ∀ k : ℕ, k ≤ N →
      ContDiffAt ℝ (n : ℕ) (fun p : E × ℝ => ψ p.1 ((k : ℝ) * (p.2 / (N : ℝ)))) (x₁, t₁) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hev : (fun p : E × ℝ => ψ p.1 (((0 : ℕ) : ℝ) * (p.2 / (N : ℝ)))) =ᶠ[𝓝 (x₁, t₁)]
            Prod.fst := by
          filter_upwards [hΩ₀_open.mem_nhds ⟨hx₁, ht₁⟩] with p hp
          simp [hψ0 p.1 hp.1]
        exact contDiff_fst.contDiffAt.congr_of_eventuallyEq hev
    | succ k ih =>
        intro hk1
        have hk : k < N := Nat.lt_of_succ_le hk1
        have hcd_k : ContDiffAt ℝ (n : ℕ)
            (fun p : E × ℝ => ψ p.1 ((k : ℝ) * (p.2 / (N : ℝ)))) (x₁, t₁) :=
          ih (le_of_lt hk)
        obtain ⟨q, hqS, hq_ball⟩ := hex_center k hk
        let z : E := (q : E)
        have hz_R : z ∈ ball x₀ R := hK_sub_R q.2
        have hεz_ge : ε_min ≤ ε_z z := hε_min_le q hqS
        have ht₁_step : t₁ / (N : ℝ) ∈ Ioo (-ε_z z) (ε_z z) := by
          rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hN_pos]
          linarith [hstep_lt, hε_min_pos]
        -- Composition `(p) ↦ φ_z (ψ p.1 (k * (p.2 / N))) (p.2 / N)` is `ContDiffAt ℝ n` at `(x₁, t₁)`
        let arg_fn : E × ℝ → E × ℝ :=
          fun p => (ψ p.1 ((k : ℝ) * (p.2 / (N : ℝ))), p.2 / (N : ℝ))
        have harg_cd : ContDiffAt ℝ (n : ℕ) arg_fn (x₁, t₁) :=
          hcd_k.prodMk (contDiff_snd.contDiffAt.div_const (N : ℝ))
        have harg_mem : arg_fn (x₁, t₁) ∈ ball z (r_z z) ×ˢ Ioo (-ε_z z) (ε_z z) :=
          ⟨hq_ball, ht₁_step⟩
        have hφ_at : ContDiffAt ℝ (n : ℕ) (uncurry (φ_z z)) (arg_fn (x₁, t₁)) :=
          (hφ_cd z hz_R).contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds harg_mem)
        have hcomp_cd : ContDiffAt ℝ (n : ℕ) (uncurry (φ_z z) ∘ arg_fn) (x₁, t₁) :=
          hφ_at.comp (x₁, t₁) harg_cd
        -- Show `ψ p.1 ((k + 1) * (p.2 / N)) = φ_z (ψ p.1 (k * (p.2 / N))) (p.2 / N)` near `(x₁, t₁)`
        have harg_cont : ContinuousAt arg_fn (x₁, t₁) := harg_cd.continuousAt
        have hnhds1 : arg_fn ⁻¹' (ball z (r_z z) ×ˢ Ioo (-ε_z z) (ε_z z)) ∈ 𝓝 (x₁, t₁) :=
          harg_cont.preimage_mem_nhds ((isOpen_ball.prod isOpen_Ioo).mem_nhds harg_mem)
        let δ_rem : ℝ := min (ε_z z) ((ε₀ - |t₁|) / 2)
        have hδ_rem_pos : 0 < δ_rem := lt_min (hε_z z hz_R) (by linarith [ht₁_abs])
        have hnhds2 : ball x₀ r₀ ×ˢ ball t₁ (min ((ε₀ - |t₁|) / 2) (δ_rem / 2)) ∈ 𝓝 (x₁, t₁) :=
          (isOpen_ball.prod isOpen_ball).mem_nhds
            ⟨hx₁, mem_ball_self (lt_min (by linarith [ht₁_abs]) (half_pos hδ_rem_pos))⟩
        have hev : (fun p : E × ℝ => ψ p.1 (((k + 1 : ℕ) : ℝ) * (p.2 / (N : ℝ)))) =ᶠ[𝓝 (x₁, t₁)]
            (uncurry (φ_z z) ∘ arg_fn) := by
          filter_upwards [hnhds1, hnhds2] with ⟨x, t⟩ h1 ⟨hx_r₀, ht_b⟩
          have hy_ball : ψ x ((k : ℝ) * (t / (N : ℝ))) ∈ ball z (r_z z) := h1.1
          have ht_dist : |t - t₁| < min ((ε₀ - |t₁|) / 2) (δ_rem / 2) := by
            simpa [Real.dist_eq] using ht_b
          have ht_abs : |t| < (ε₀ + |t₁|) / 2 := by
            have htri : |t| ≤ |t₁| + |t - t₁| := by
              calc
                |t| = |t₁ + (t - t₁)| := by ring_nf
                _ ≤ |t₁| + |t - t₁| := abs_add_le _ _
            have hlt1 : |t - t₁| < (ε₀ - |t₁|) / 2 :=
              lt_of_lt_of_le ht_dist (min_le_left _ _)
            linarith
          have ht_lt_ε₀ : |t| < ε₀ := by linarith [ht_abs, ht₁_abs]
          let η_loc : ℝ := min (ε_z z) (|t / (N : ℝ)| + (ε₀ - |t|) / 2)
          have hη_pos : 0 < η_loc :=
            lt_min (hε_z z hz_R) (add_pos_of_nonneg_of_pos (abs_nonneg _) (by linarith))
          have hstep_in_η : t / (N : ℝ) ∈ Ioo (-η_loc) η_loc := by
            rw [Set.mem_Ioo, ← abs_lt]
            refine lt_min (abs_lt.mpr h1.2) ?_
            linarith
          have hshift_in_ε₀ : ∀ τ ∈ Ioo (-η_loc) η_loc,
              (k : ℝ) * (t / (N : ℝ)) + τ ∈ Ioo (-ε₀) ε₀ := by
            intro τ hτ
            rw [Set.mem_Ioo, ← abs_lt]
            have hτ_abs : |τ| < |t / (N : ℝ)| + (ε₀ - |t|) / 2 :=
              lt_of_lt_of_le (abs_lt.mpr hτ) (min_le_right _ _)
            have hk_le : (k : ℝ) ≤ (N : ℝ) - 1 := by
              have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk1
              linarith
            have hk_prod : |(k : ℝ) * (t / (N : ℝ))| ≤ ((N : ℝ) - 1) * |t / (N : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
              exact mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
            have hsum_id : ((N : ℝ) - 1) * |t / (N : ℝ)| + |t / (N : ℝ)| = |t| := by
              calc
                ((N : ℝ) - 1) * |t / (N : ℝ)| + |t / (N : ℝ)|
                  = (N : ℝ) * (|t| / (N : ℝ)) := by
                      rw [abs_div, abs_of_pos hN_pos]; ring
                _ = |t| := mul_div_cancel₀ _ hN_ne
            calc
              |(k : ℝ) * (t / (N : ℝ)) + τ|
                ≤ |(k : ℝ) * (t / (N : ℝ))| + |τ| := abs_add_le _ _
              _ < ((N : ℝ) - 1) * |t / (N : ℝ)| + (|t / (N : ℝ)| + (ε₀ - |t|) / 2) :=
                  add_lt_add_of_le_of_lt hk_prod hτ_abs
              _ = |t| + (ε₀ - |t|) / 2 := by linarith [hsum_id]
              _ < ε₀ := by linarith [ht_lt_ε₀]
          let y_base : E := ψ x ((k : ℝ) * (t / (N : ℝ)))
          have heq_ode := ODE_solution_unique_of_mem_Ioo
            (v := fun _ : ℝ => F) (s := fun _ : ℝ => ball x₀ R) (K := K_lip)
            (a := -η_loc) (b := η_loc) (t₀ := 0)
            (fun _ _ => hLip_R) ⟨by linarith, by linarith⟩
            (fun τ hτ => by
              have hsh := hshift_in_ε₀ τ hτ
              have hode_sh := hψ_ode x hx_r₀ ((k : ℝ) * (t / (N : ℝ)) + τ) hsh
              have hlin : HasDerivAt (fun u : ℝ => (k : ℝ) * (t / (N : ℝ)) + u) 1 τ := by
                simpa using (hasDerivAt_id τ).const_add ((k : ℝ) * (t / (N : ℝ)))
              have hc := hode_sh.2.scomp τ hlin
              change HasDerivAt (fun u : ℝ => ψ x ((k : ℝ) * (t / (N : ℝ)) + u))
                ((1 : ℝ) • F (ψ x ((k : ℝ) * (t / (N : ℝ)) + τ))) τ at hc
              exact ⟨by simpa using hc, hode_sh.1⟩)
            (fun τ hτ => by
              have hτ_z : τ ∈ Ioo (-ε_z z) (ε_z z) :=
                ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hτ.1,
                 lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
              have hode_φ := hφ_ode z hz_R y_base hy_ball τ hτ_z
              exact ⟨hode_φ.2, hode_φ.1⟩)
            (by dsimp [y_base]; rw [add_zero, hφ0 z hz_R _ hy_ball])
            hstep_in_η
          change ψ x (((k + 1 : ℕ) : ℝ) * (t / (N : ℝ))) = φ_z z y_base (t / (N : ℝ))
          have hidx : ((k + 1 : ℕ) : ℝ) * (t / (N : ℝ)) =
              (k : ℝ) * (t / (N : ℝ)) + t / (N : ℝ) := by push_cast; ring
          rw [hidx]
          exact heq_ode
        exact hcomp_cd.congr_of_eventuallyEq hev
  have hN := hind N le_rfl
  refine hN.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  change ψ p.1 p.2 = ψ p.1 ((N : ℝ) * (p.2 / (N : ℝ)))
  rw [mul_div_cancel₀ _ hN_ne]

/-! ### 2A. Homogeneous linear ODE fundamental matrix on `(Fin m → ℝ)` and transverse geodesic flowbox -/

/-- Fundamental basis solutions for a smooth parameter-dependent linear ODE system
`∂_s w_i(y, s) = ∑_j A(y, s)_{ij} w_j(y, s)` on `(Fin m → ℝ)`: around `(y₀, 0)` with `y₀ ∈ W_p`,
there exist `r_ode > 0` and `δ_ode ∈ (0, δ₁)` such that for every `δ₂ ∈ (0, δ_ode]` and
`s_- ∈ Ioo (-δ₂) δ₂`, there are `m` smooth fundamental column maps
`Φ : Fin m → E_p × ℝ → (Fin m → ℝ)` on `ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂` solving the linear ODE
with `Φ k (y, s_-) = basisVecFin m k`. -/
private lemma exists_smooth_linear_ode_fundamental_fin
    {E_p : Type*} [NormedAddCommGroup E_p] [NormedSpace ℝ E_p] [FiniteDimensional ℝ E_p]
    {m : ℕ} {W_p : Set E_p} (hW_p : IsOpen W_p) {y₀ : E_p} (hy₀ : y₀ ∈ W_p)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {A : E_p × ℝ → Fin m → Fin m → ℝ}
    (hA : ∀ i j : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p i j) (W_p ×ˢ Ioo (-δ₁) δ₁)) :
    ∃ (r_ode δ_ode : ℝ),
      0 < r_ode ∧ 0 < δ_ode ∧ δ_ode < δ₁ ∧ ball y₀ r_ode ⊆ W_p ∧
      ∀ (δ₂ s_m : ℝ), 0 < δ₂ → δ₂ ≤ δ_ode → s_m ∈ Ioo (-δ₂) δ₂ →
        ∃ Φ : Fin m → E_p × ℝ → (Fin m → ℝ),
          (∀ k i : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Φ k p i)
            (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, Φ k (y, s_m) = basisVecFin m k) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, ∀ s ∈ Ioo (-δ₂) δ₂, ∀ i : Fin m,
            HasDerivAt (fun τ => Φ k (y, τ) i)
              (∑ j : Fin m, A (y, s) i j * Φ k (y, s) j) s) := by
  let Ω_lin : Set (E_p × ℝ × (Fin m → ℝ)) :=
    W_p ×ˢ (Ioo (-δ₁) δ₁ ×ˢ (univ : Set (Fin m → ℝ)))
  have hΩ_lin_open : IsOpen Ω_lin := hW_p.prod (isOpen_Ioo.prod isOpen_univ)
  let F_lin : E_p × ℝ × (Fin m → ℝ) → E_p × ℝ × (Fin m → ℝ) :=
    fun q => ((0 : E_p), (1 : ℝ), fun i => ∑ j : Fin m, A (q.1, q.2.1) i j * q.2.2 j)
  have hF_lin_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_lin Ω_lin := by
    have hproj12 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => (q.1, q.2.1)) Ω_lin :=
      contDiff_fst.contDiffOn.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn
    have hmaps12 : MapsTo (fun q : E_p × ℝ × (Fin m → ℝ) => (q.1, q.2.1))
        Ω_lin (W_p ×ˢ Ioo (-δ₁) δ₁) := fun q hq => ⟨hq.1, hq.2.1⟩
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => fun i : Fin m =>
          ∑ j : Fin m, A (q.1, q.2.1) i j * q.2.2 j) Ω_lin := by
      rw [contDiffOn_pi]
      intro i
      refine ContDiffOn.sum fun j _ => ?_
      have hAij : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : E_p × ℝ × (Fin m → ℝ) => A (q.1, q.2.1) i j) Ω_lin :=
        ((hA i j).comp hproj12 hmaps12).congr fun _ _ => rfl
      have hqj : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : E_p × ℝ × (Fin m → ℝ) => q.2.2 j) Ω_lin :=
        ((ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact hAij.mul hqj
    exact contDiffOn_const.prodMk (contDiffOn_const.prodMk hw_cd)
  have h0_mem : (y₀, ((0 : ℝ), (0 : Fin m → ℝ))) ∈ Ω_lin :=
    ⟨hy₀, ⟨by linarith, by linarith⟩, trivial⟩
  obtain ⟨r₀, ε₀, ψ, hr₀, hε₀, hball_sub, hψ_cd, hψ0, hψ_ode⟩ :=
    exists_smooth_ode_flow hΩ_lin_open hF_lin_cd (y₀, (0, 0)) h0_mem
  let r_ode : ℝ := r₀ / 2
  let δ_ode : ℝ := min (δ₁ / 2) (min (r₀ / 4) (ε₀ / 4))
  have hr_ode_pos : 0 < r_ode := half_pos hr₀
  have hδ_ode_pos : 0 < δ_ode :=
    lt_min (half_pos hδ₁) (lt_min (by positivity) (by positivity))
  have hδ_ode_lt : δ_ode < δ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hball_Wp : ball y₀ r_ode ⊆ W_p := by
    intro y hy
    have hmem : (y, ((0 : ℝ), (0 : Fin m → ℝ))) ∈ ball (y₀, (0, 0)) r₀ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self]
      exact max_lt (lt_trans (mem_ball.mp hy) (half_lt_self hr₀)) (max_lt hr₀ hr₀)
    exact (hball_sub hmem).1
  refine ⟨r_ode, δ_ode, hr_ode_pos, hδ_ode_pos, hδ_ode_lt, hball_Wp, ?_⟩
  intro δ₂ s_m hδ₂_pos hδ₂_le hs_m
  let c : ℝ := r₀ / 2
  have hc_pos : 0 < c := half_pos hr₀
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hinit_in_ball : ∀ (k : Fin m), ∀ y ∈ ball y₀ r_ode,
      (y, (s_m, c • basisVecFin m k)) ∈ ball (y₀, (0, 0)) r₀ := by
    intro k y hy
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hy_lt : dist y y₀ < r₀ := lt_trans (mem_ball.mp hy) (half_lt_self hr₀)
    have hs_lt : dist s_m 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have h1 : δ₂ ≤ r₀ / 4 :=
        hδ₂_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [hs_m.1, hr₀], by linarith [hs_m.2, hr₀]⟩
    have hw_lt : dist (c • basisVecFin m k) 0 < r₀ := by
      rw [dist_zero_right, pi_norm_lt_iff hr₀]
      intro i
      simp only [Pi.smul_apply, basisVecFin, smul_eq_mul, Real.norm_eq_abs]
      split_ifs
      · rw [mul_one, abs_of_pos hc_pos]; exact half_lt_self hr₀
      · rw [mul_zero, abs_zero]; exact hr₀
    exact max_lt hy_lt (max_lt hs_lt hw_lt)
  have htime_in_Ioo : ∀ s ∈ Ioo (-δ₂) δ₂, s - s_m ∈ Ioo (-ε₀) ε₀ := by
    intro s hs
    have h1 : δ₂ ≤ ε₀ / 4 :=
      hδ₂_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hs.1, hs_m.2, hε₀], by linarith [hs.2, hs_m.1, hε₀]⟩
  -- Along `ψ (y, (s_m, w₀)) t`, the first component is constantly `y` and the second is `s_m + t`
  have hψ_fst_snd : ∀ (k : Fin m), ∀ y ∈ ball y₀ r_ode, ∀ t ∈ Ioo (-ε₀) ε₀,
      (ψ (y, (s_m, c • basisVecFin m k)) t).1 = y ∧
      (ψ (y, (s_m, c • basisVecFin m k)) t).2.1 = s_m + t := by
    intro k y hy t ht
    let q_init := (y, (s_m, c • basisVecFin m k))
    have hq_mem : q_init ∈ ball (y₀, (0, 0)) r₀ := hinit_in_ball k y hy
    have h0_in : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
    have hd_fst : ∀ τ ∈ Ioo (-ε₀) ε₀,
        HasDerivAt (fun u => (ψ q_init u).1) (0 : E_p) τ := fun τ hτ =>
      (ContinuousLinearMap.fst ℝ E_p (ℝ × (Fin m → ℝ))).hasFDerivAt.comp_hasDerivAt τ
        (hψ_ode q_init hq_mem τ hτ).2
    have hd_snd : ∀ τ ∈ Ioo (-ε₀) ε₀,
        HasDerivAt (fun u => (ψ q_init u).2.1 - (s_m + u)) (0 : ℝ) τ := by
      intro τ hτ
      have h1 : HasDerivAt (fun u => (ψ q_init u).2.1) (1 : ℝ) τ :=
        ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ E_p (ℝ × (Fin m → ℝ)))).hasFDerivAt.comp_hasDerivAt τ
          (hψ_ode q_init hq_mem τ hτ).2
      have h2 : HasDerivAt (fun u : ℝ => s_m + u) (1 : ℝ) τ := by
        simpa using (hasDerivAt_id' τ).const_add s_m
      convert h1.sub h2 using 1
      ring
    have hfst_eq : (ψ q_init t).1 = (ψ q_init 0).1 := by
      refine (convex_Ioo (-ε₀) ε₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd_fst τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) ht h0_in
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd_fst τ hτ).differentiableAt]
      ext1
      simpa using (hd_fst τ hτ).deriv
    have hsnd_eq : (ψ q_init t).2.1 - (s_m + t) = (ψ q_init 0).2.1 - (s_m + 0) := by
      refine (convex_Ioo (-ε₀) ε₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd_snd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) ht h0_in
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd_snd τ hτ).differentiableAt]
      ext1
      simpa using (hd_snd τ hτ).deriv
    rw [hψ0 q_init hq_mem] at hfst_eq hsnd_eq
    simp only [q_init, add_zero, sub_self] at hfst_eq hsnd_eq
    exact ⟨hfst_eq, sub_eq_zero.mp hsnd_eq⟩
  let Φ : Fin m → E_p × ℝ → (Fin m → ℝ) :=
    fun k p => c⁻¹ • (ψ (p.1, (s_m, c • basisVecFin m k)) (p.2 - s_m)).2.2
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro k i
    let arg_k : E_p × ℝ → (E_p × ℝ × (Fin m → ℝ)) × ℝ :=
      fun p => ((p.1, (s_m, c • basisVecFin m k)), p.2 - s_m)
    have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞) arg_k (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂) :=
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)).prodMk
        (contDiff_snd.sub contDiff_const) |>.contDiffOn
    have harg_maps : MapsTo arg_k (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)
        (ball (y₀, (0, 0)) r₀ ×ˢ Ioo (-ε₀) ε₀) :=
      fun p hp => ⟨hinit_in_ball k p.1 hp.1, htime_in_Ioo p.2 hp.2⟩
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ ∘ arg_k) (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂) :=
      hψ_cd.comp harg_cd harg_maps
    have hpi : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => c⁻¹ * q.2.2 i) :=
      contDiff_const.mul
        (((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).contDiff).comp
          (contDiff_snd.comp contDiff_snd))
    exact (hpi.comp_contDiffOn hcomp).congr fun p _ => rfl
  · intro k y hy
    dsimp [Φ]
    rw [sub_self, hψ0 _ (hinit_in_ball k y hy), inv_smul_smul₀ hc_ne]
  · intro k y hy s hs i
    let q_init := (y, (s_m, c • basisVecFin m k))
    have hq_mem : q_init ∈ ball (y₀, (0, 0)) r₀ := hinit_in_ball k y hy
    have ht_mem : s - s_m ∈ Ioo (-ε₀) ε₀ := htime_in_Ioo s hs
    have hode_i : HasDerivAt (fun u : ℝ => (ψ q_init u).2.2 i)
        ((F_lin (ψ q_init (s - s_m))).2.2 i) (s - s_m) :=
      (((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ E_p (ℝ × (Fin m → ℝ))))).hasFDerivAt.comp_hasDerivAt
            (s - s_m) (hψ_ode q_init hq_mem (s - s_m) ht_mem).2)
    have hsh : HasDerivAt (fun τ : ℝ => τ - s_m) (1 : ℝ) s := by
      simpa using (hasDerivAt_id' s).sub_const s_m
    have hcoord_i : HasDerivAt (fun τ : ℝ => (ψ q_init (τ - s_m)).2.2 i)
        ((F_lin (ψ q_init (s - s_m))).2.2 i) s := by
      have hc0 : HasDerivAt ((fun u : ℝ => (ψ q_init u).2.2 i) ∘ fun τ : ℝ => τ - s_m)
          (((F_lin (ψ q_init (s - s_m))).2.2 i) * 1) s := HasDerivAt.comp s hode_i hsh
      rw [mul_one] at hc0
      exact hc0
    have hfs := hψ_fst_snd k y hy (s - s_m) ht_mem
    have hrhs : c⁻¹ * ((F_lin (ψ q_init (s - s_m))).2.2 i) =
        ∑ j : Fin m, A (y, s) i j * Φ k (y, s) j := by
      dsimp [F_lin, Φ]
      rw [hfs.1, hfs.2, add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change c⁻¹ * (A (y, s) i j * (ψ q_init (s - s_m)).2.2 j) =
        A (y, s) i j * (c⁻¹ * (ψ q_init (s - s_m)).2.2 j)
      ring
    have hcm := hcoord_i.const_mul c⁻¹
    rw [hrhs] at hcm
    exact hcm

/-- Uniqueness of solutions to a continuous linear ODE system on an open interval `Ioo a b`:
if `u₁, u₂ : ℝ → (Fin m → ℝ)` satisfy the same linear ODE `u'_i(s) = ∑_j A(s)_{ij} u_j(s)` on
`Ioo a b` and agree at `s₀ ∈ Ioo a b`, then `u₁ = u₂` everywhere on `Ioo a b`. -/
private lemma linear_ode_fin_unique_on_Ioo
    {m : ℕ} {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {A : ℝ → Fin m → Fin m → ℝ}
    (hA_cont : ∀ i j : Fin m, ContinuousOn (fun s => A s i j) (Ioo a b))
    {u₁ u₂ : ℝ → (Fin m → ℝ)}
    (hinit : u₁ s₀ = u₂ s₀)
    (hu₁ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₁ τ i) (∑ j : Fin m, A s i j * u₁ s j) s)
    (hu₂ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₂ τ i) (∑ j : Fin m, A s i j * u₂ s j) s) :
    ∀ s ∈ Ioo a b, u₁ s = u₂ s := by
  intro s₁ hs₁
  let lo : ℝ := min s₀ s₁
  let hi : ℝ := max s₀ s₁
  have hlo_gt : a < lo := lt_min hs₀.1 hs₁.1
  have hhi_lt : hi < b := max_lt hs₀.2 hs₁.2
  let a' : ℝ := (a + lo) / 2
  let b' : ℝ := (hi + b) / 2
  have ha'_gt : a < a' := by dsimp [a']; linarith
  have ha'_lt_lo : a' < lo := by dsimp [a']; linarith
  have hhi_lt_b' : hi < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have hIcc_sub : Icc a' b' ⊆ Ioo a b :=
    fun s hs => ⟨lt_of_lt_of_le ha'_gt hs.1, lt_of_le_of_lt hs.2 hb'_lt⟩
  let B_fn : ℝ → ℝ := fun s => ∑ i : Fin m, ∑ j : Fin m, |A s i j|
  have hB_cont : ContinuousOn B_fn (Icc a' b') :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hA_cont i j).mono hIcc_sub).abs
  have hIcc_ne : (Icc a' b').Nonempty := ⟨s₀, ⟨le_of_lt (lt_of_lt_of_le ha'_lt_lo (min_le_left _ _)),
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hhi_lt_b')⟩⟩
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hB_cont
  let K_real : ℝ := max (B_fn s_max) 0
  have hK_nn : 0 ≤ K_real := le_max_right _ _
  let K_lip : ℝ≥0 := ⟨K_real, hK_nn⟩
  let v_lin : ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun s w i => ∑ j : Fin m, A s i j * w j
  have hlip : ∀ s ∈ Ioo a' b', LipschitzOnWith K_lip (v_lin s) univ := by
    intro s hs
    have hs_Icc : s ∈ Icc a' b' := Ioo_subset_Icc_self hs
    have hBs : B_fn s ≤ K_real := (hs_max hs_Icc).trans (le_max_left _ _)
    refine LipschitzWith.lipschitzOnWith ?_
    apply LipschitzWith.of_dist_le_mul
    intro w₁ w₂
    rw [dist_eq_norm, dist_eq_norm]
    change ‖v_lin s w₁ - v_lin s w₂‖ ≤ K_real * ‖w₁ - w₂‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))]
    intro i
    simp only [v_lin, Pi.sub_apply, Real.norm_eq_abs, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ j : Fin m, A s i j * (w₁ j - w₂ j)|
        ≤ ∑ j : Fin m, |A s i j * (w₁ j - w₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |A s i j| * |w₁ j - w₂ j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin m, |A s i j| * ‖w₁ - w₂‖ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (w₁ - w₂) j) (abs_nonneg _)
      _ = (∑ j : Fin m, |A s i j|) * ‖w₁ - w₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ B_fn s * ‖w₁ - w₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun k : Fin m => ∑ j : Fin m, |A s k j|)
            (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
      _ ≤ (K_lip : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hBs (norm_nonneg _)
  have hs₀_in : s₀ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_lo (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hhi_lt_b'⟩
  have hs₁_in : s₁ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_lo (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hhi_lt_b'⟩
  have hpi_deriv : ∀ (u : ℝ → Fin m → ℝ) (s : ℝ),
      (∀ i : Fin m, HasDerivAt (fun τ => u τ i) (v_lin s (u s) i) s) →
      HasDerivAt u (v_lin s (u s)) s := by
    intro u s hu
    have hsum : u = fun τ => ∑ i : Fin m, (u τ i) • basisVecFin m i :=
      funext fun τ => vecFin_eq_sum_basisVecFin (u τ)
    have hsum_v : v_lin s (u s) = ∑ i : Fin m, (v_lin s (u s) i) • basisVecFin m i :=
      vecFin_eq_sum_basisVecFin (v_lin s (u s))
    conv => enter [1]; rw [hsum]
    rw [hsum_v]
    exact HasDerivAt.fun_sum fun i _ => (hu i).smul_const (basisVecFin m i)
  exact ODE_solution_unique_of_mem_Ioo hlip hs₀_in
    (fun s hs => ⟨hpi_deriv u₁ s (hu₁ s (hIcc_sub (Ioo_subset_Icc_self hs))), trivial⟩)
    (fun s hs => ⟨hpi_deriv u₂ s (hu₂ s (hIcc_sub (Ioo_subset_Icc_self hs))), trivial⟩)
    hinit hs₁_in

/-- General deformation-tensor / symmetrized covariant-derivative identity
`(D_γ X♭)_δ + (D_δ X♭)_γ = (ℒ_X g)_{γδ}` for any `C¹` vector field `X` on `(U, g)`. -/
lemma covDerivCovec4_add_swap_eq_lieDerivMetric4
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun x => X x μ) U)
    {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    covDerivCovec4 g X x γ δ + covDerivCovec4 g X x δ γ = lieDerivMetric4 X g x γ δ := by
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hX_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => X z a) x := fun a =>
    ((hX a).contDiffAt (hg.open_domain.mem_nhds hx)).differentiableAt one_ne_zero
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hGinv : ∀ ρ τ : Fin 4,
      (∑ σ : Fin 4, (g x)⁻¹ σ τ * g x σ ρ) = if τ = ρ then 1 else 0 := fun ρ τ => by
    have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
      have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) b) a
      simpa [Matrix.transpose_apply] using this
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) τ) ρ
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [← hmul]
    exact Finset.sum_congr rfl fun σ _ => by rw [hinv_symm σ τ]
  have hd_low : ∀ a b : Fin 4,
      pderiv4 a (fun y => covectorLower4 g X y b) x =
        ∑ μ : Fin 4, (pderiv4 a (fun y => g y b μ) x * X x μ +
          g x b μ * pderiv4 a (fun y => X y μ) x) := by
    intro a b
    unfold covectorLower4
    rw [pderiv4_sum univ (fun μ _ => (hg_diff b μ).fun_mul (hX_diff μ)) a]
    exact Finset.sum_congr rfl fun μ _ => pderiv4_mul (hg_diff b μ) (hX_diff μ) a
  have hchris_X :
      (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 γ (fun y => g y δ ρ) x +
           pderiv4 δ (fun y => g y γ ρ) x -
           pderiv4 ρ (fun y => g y γ δ) x) * X x ρ := by
    unfold christoffel4 covectorLower4
    have hrew :
        (∑ σ : Fin 4,
          ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (pderiv4 γ (fun y => g y δ τ) x +
             pderiv4 δ (fun y => g y γ τ) x -
             pderiv4 τ (fun y => g y γ δ) x)) *
          (∑ ρ : Fin 4, g x σ ρ * X x ρ)) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ τ : Fin 4,
          (∑ σ : Fin 4, (g x)⁻¹ σ τ * g x σ ρ) *
            (pderiv4 γ (fun y => g y δ τ) x +
             pderiv4 δ (fun y => g y γ τ) x -
             pderiv4 τ (fun y => g y γ δ) x) * X x ρ := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    simp_rw [hGinv]
    simp
  have hsymm_c : ∀ σ : Fin 4, christoffel4 g x σ δ γ = christoffel4 g x σ γ δ :=
    fun σ => christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ δ γ
  unfold covDerivCovec4 lieDerivMetric4
  simp_rw [hsymm_c, hd_low γ δ, hd_low δ γ, hchris_X]
  simp only [Fin.sum_univ_four]
  simp_rw [hgs δ 0, hgs δ 1, hgs δ 2, hgs δ 3]
  ring

/-- Time-independence `h(t, q) = h(0, q)` and partial-derivative stationarity on
`stationaryCylinder4 W` for any `C¹` scalar function `h` with `T(h) = 0`. -/
lemma scalar_spacetimePoint4_eq_of_stationary
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_cd : ContDiffOn ℝ 1 h (stationaryCylinder4 W))
    (hh_stat : ∀ x ∈ stationaryCylinder4 W, dirDeriv4 h x (stationaryVec4 x) = 0)
    {q : Vec3} (hq : q ∈ W) (t : ℝ) :
    h (spacetimePoint4 t q) = h (spacetimePoint4 0 q) := by
  let φ : ℝ → ℝ := fun s => h (spacetimePoint4 s q)
  have hU_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  have hφ_diff : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 W := by
      simpa [stationaryCylinder4] using hq
    have hh_diff : DifferentiableAt ℝ h (spacetimePoint4 s q) :=
      (hh_cd.contDiffAt (hU_open.mem_nhds hxs)).differentiableAt one_ne_zero
    have hcurve : ∀ α : Fin 4,
        HasDerivAt (fun u : ℝ => spacetimePoint4 u q α) (basisVec4 0 α) s := by
      intro α
      refine Fin.cases ?_ ?_ α
      · simpa [spacetimePoint4, basisVec4] using hasDerivAt_id' s
      · intro i; simpa [spacetimePoint4, basisVec4] using hasDerivAt_const s (q i)
    have hcomp := hasDerivAt_comp_vec4_curve hh_diff hcurve
    have h0 := hh_stat (spacetimePoint4 s q) hxs
    unfold dirDeriv4 stationaryVec4 at h0
    rwa [h0] at hcomp
  exact is_const_of_deriv_eq_zero (fun s => (hφ_diff s).differentiableAt)
    (fun s => (hφ_diff s).deriv) t 0

/-- Partial derivative `∂_α h(t, q) = ∂_α h(0, q)` when `h(s, r) = h(0, r)` on open
`stationaryCylinder4 W`. -/
lemma pderiv4_spacetimePoint4_eq_of_time_indep
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_diff0 : ∀ q ∈ W, DifferentiableAt ℝ h (spacetimePoint4 0 q))
    (hh_eq : ∀ q ∈ W, ∀ s : ℝ, h (spacetimePoint4 s q) = h (spacetimePoint4 0 q))
    {q : Vec3} (hq : q ∈ W) (t : ℝ) (α : Fin 4) :
    pderiv4 α h (spacetimePoint4 t q) = pderiv4 α h (spacetimePoint4 0 q) := by
  have hU_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  let shift : Vec4 → Vec4 := fun y => y + (-t) • basisVec4 0
  have hev : h =ᶠ[nhds (spacetimePoint4 t q)] (fun y => h (shift y)) := by
    filter_upwards [hU_open.mem_nhds (by simpa [stationaryCylinder4] using hq)] with y hy
    have hshift_eq : shift y = spacetimePoint4 (y 0 - t) (spatialProj4 y) := by
      ext β
      refine Fin.cases ?_ ?_ β
      · simp [shift, basisVec4]; ring
      · intro i; simp [shift, basisVec4, spatialProj4]
    rw [hshift_eq, hh_eq (spatialProj4 y) hy (y 0 - t),
        ← hh_eq (spatialProj4 y) hy (y 0), spacetimePoint4_eta]
  rw [pderiv4_eq_of_eventuallyEq hev α]
  have hshift_pt : shift (spacetimePoint4 t q) = spacetimePoint4 0 q := by
    ext β; refine Fin.cases ?_ ?_ β <;> simp [shift, basisVec4]
  have hd0 : DifferentiableAt ℝ h (shift (spacetimePoint4 t q)) := by
    rw [hshift_pt]; exact hh_diff0 q hq
  have hshift_diff : DifferentiableAt ℝ shift (spacetimePoint4 t q) :=
    differentiableAt_id.add (differentiableAt_const _)
  rw [pderiv4_comp_vec4 hd0 hshift_diff α, hshift_pt]
  have hJ : ∀ m : Fin 4, jacobianMat4 shift (spacetimePoint4 t q) m α = if m = α then 1 else 0 := by
    intro m
    unfold jacobianMat4
    simp only [Matrix.of_apply, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pderiv4_add (differentiableAt_coord4 m _) (differentiableAt_const _) α,
        pderiv4_coord α m, pderiv4_const, add_zero]
  simp [hJ]

/-- Vanishing time partial derivative `∂₀ h(x) = 0` for any time-independent function on
`stationaryCylinder4 W`. -/
lemma pderiv4_zero_of_time_indep
    {W : Set Vec3} {h : Vec4 → ℝ}
    (hh_eq : ∀ q ∈ W, ∀ s : ℝ, h (spacetimePoint4 s q) = h (spacetimePoint4 0 q))
    {x : Vec4} (hx : x ∈ stationaryCylinder4 W) :
    pderiv4 0 h x = 0 := by
  have hconst : HasDerivAt (fun τ : ℝ => h (x + τ • basisVec4 0)) 0 0 := by
    have hev : (fun τ : ℝ => h (x + τ • basisVec4 0)) =ᶠ[nhds 0]
        fun _ => h (spacetimePoint4 0 (spatialProj4 x)) := by
      refine Filter.Eventually.of_forall fun τ => ?_
      have h1 : x + τ • basisVec4 0 = spacetimePoint4 (x 0 + τ) (spatialProj4 x) := by
        ext β
        refine Fin.cases ?_ ?_ β
        · simp [basisVec4]
        · intro i; simp [basisVec4, spatialProj4]
      dsimp only
      rw [h1, hh_eq (spatialProj4 x) hx (x 0 + τ)]
    exact (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
  by_cases hdiff : DifferentiableAt ℝ h x
  · exact pderiv4_eq_of_hasDerivAt hdiff hconst
  · unfold pderiv4
    rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

/-- A `C¹` vector field `X` commuting with `T = ∂₀` (`[T, X] = 0`) on `stationaryCylinder4 W` is
independent of `t = x 0`. -/
lemma vecField_spacetimePoint4_eq_of_commutes_stationary
    {W : Set Vec3} (hW : IsOpen W) {X : VecField4}
    (hX_cd : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun x => X x μ) (stationaryCylinder4 W))
    (hcomm : ∀ x ∈ stationaryCylinder4 W, lieBracket4 stationaryVec4 X x = 0)
    {q : Vec3} (hq : q ∈ W) (t : ℝ) :
    X (spacetimePoint4 t q) = X (spacetimePoint4 0 q) := by
  ext μ
  refine scalar_spacetimePoint4_eq_of_stationary hW (hX_cd μ) ?_ hq t
  intro x hx
  have h0 := congr_fun (hcomm x hx) μ
  unfold lieBracket4 stationaryVec4 at h0
  unfold dirDeriv4 stationaryVec4
  simpa [pderiv4_const] using h0

/-- Second covariant derivative `(D_α D_β X♭)_μ` of a lowered vector field `X♭`. -/
def covDeriv2Covec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α β μ : Fin 4) : ℝ :=
  pderiv4 α (fun y => covDerivCovec4 g X y β μ) x -
  ∑ τ : Fin 4,
    (christoffel4 g x τ α β * covDerivCovec4 g X x τ μ +
     christoffel4 g x τ α μ * covDerivCovec4 g X x β τ)

/-- Directional covariant derivative `(D_v T)_{αβ}` of a `(0, 2)` tensor field `T : Sym2Field4`. -/
def covDerivSym2Along4 (g : Sym2Field4) (v : Vec4) (T : Sym2Field4) (x : Vec4) (α β : Fin 4) : ℝ :=
  (∑ ρ : Fin 4, v ρ * pderiv4 ρ (fun y => T y α β) x) -
  ∑ ρ : Fin 4, v ρ *
    ∑ τ : Fin 4, (christoffel4 g x τ ρ α * T x τ β + christoffel4 g x τ ρ β * T x α τ)

/-- Covariant derivative `(D_β L)^ρ` of a `(1, 0)` vector field `L`. -/
def covDerivVecSlot4 (g : Sym2Field4) (L : VecField4) (x : Vec4) (ρ β : Fin 4) : ℝ :=
  pderiv4 β (fun y => L y ρ) x +
  ∑ τ : Fin 4, christoffel4 g x ρ β τ * L x τ
private lemma contDiff_spacetimePoint4_zero :
    ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) := by
  rw [contDiff_pi]
  intro μ
  refine Fin.cases ?_ ?_ μ
  · exact contDiff_const
  · intro i
    exact (coordCLM3 i).contDiff

private lemma contDiffOn_matrix_inv_entry4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) Ω := by
  intro x hx
  exact (contDiffAt_matrix_inv_entry4
    (fun a b => (hg a b).contDiffAt (hΩ.mem_nhds hx))
    (hdet x hx) μ ν).contDiffWithinAt

private lemma contDiffOn_riemannLow4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (a b c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemannLow4 g x a b c d) Ω := by
  unfold riemannLow4
  exact ContDiffOn.sum fun σ _ =>
    (hg a σ).mul (contDiffOn_riemann4 hΩ hg hdet σ b c d)

/-- Time-independence of a stationary Lorentzian metric `g` (`ℒ_T g = 0`), its inverse `g⁻¹`,
its Christoffel symbols `Γ^σ_{αβ}`, and its lowered Riemann tensor `R_{abcd}` on
`stationaryCylinder4 W`. -/
lemma stationary_metric_jets_time_indep
    {W : Set Vec3} (hW : IsOpen W) {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W))
    (hT : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W)) :
    (∀ q ∈ W, ∀ t : ℝ, g (spacetimePoint4 t q) = g (spacetimePoint4 0 q)) ∧
    (∀ q ∈ W, ∀ t : ℝ, (g (spacetimePoint4 t q))⁻¹ = (g (spacetimePoint4 0 q))⁻¹) ∧
    (∀ q ∈ W, ∀ t : ℝ, ∀ σ α β : Fin 4,
      christoffel4 g (spacetimePoint4 t q) σ α β =
        christoffel4 g (spacetimePoint4 0 q) σ α β) ∧
    (∀ q ∈ W, ∀ t : ℝ, ∀ a b c d : Fin 4,
      riemannLow4 g (spacetimePoint4 t q) a b c d =
        riemannLow4 g (spacetimePoint4 0 q) a b c d) := by
  have hU_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  have hg_eq : ∀ q ∈ W, ∀ t : ℝ, g (spacetimePoint4 t q) = g (spacetimePoint4 0 q) := by
    intro q hq t
    ext α β
    refine scalar_spacetimePoint4_eq_of_stationary hW ((hg.smooth α β).of_le (by simp)) ?_ hq t
    intro x hx
    have hk := hT.killing x hx α β
    unfold lieDerivMetric4 stationaryVec4 at hk
    unfold dirDeriv4 stationaryVec4
    simpa [pderiv4_const] using hk
  have hginv_eq : ∀ q ∈ W, ∀ t : ℝ,
      (g (spacetimePoint4 t q))⁻¹ = (g (spacetimePoint4 0 q))⁻¹ :=
    fun q hq t => congr_arg Inv.inv (hg_eq q hq t)
  have hdg_eq : ∀ q ∈ W, ∀ t : ℝ, ∀ μ α β : Fin 4,
      pderiv4 μ (fun y => g y α β) (spacetimePoint4 t q) =
        pderiv4 μ (fun y => g y α β) (spacetimePoint4 0 q) := by
    intro q hq t μ α β
    refine pderiv4_spacetimePoint4_eq_of_time_indep hW ?_
      (fun r hr s => by rw [hg_eq r hr s]) hq t μ
    intro r hr
    have h0r : spacetimePoint4 0 r ∈ stationaryCylinder4 W := by
      simpa [stationaryCylinder4] using hr
    exact (((hg.smooth α β).contDiffAt (hU_open.mem_nhds h0r)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hchris_eq : ∀ q ∈ W, ∀ t : ℝ, ∀ σ α β : Fin 4,
      christoffel4 g (spacetimePoint4 t q) σ α β =
        christoffel4 g (spacetimePoint4 0 q) σ α β := by
    intro q hq t σ α β
    unfold christoffel4
    rw [hginv_eq q hq t]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hdg_eq q hq t α β ρ, hdg_eq q hq t β α ρ, hdg_eq q hq t ρ α β]
  have hdet_ne : ∀ x ∈ stationaryCylinder4 W, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hchris_cd : ∀ σ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x σ α β) (stationaryCylinder4 W) :=
    fun σ α β => contDiffOn_christoffel4 hU_open hg.smooth hdet_ne σ α β
  have hdchris_eq : ∀ q ∈ W, ∀ t : ℝ, ∀ μ σ α β : Fin 4,
      pderiv4 μ (fun y => christoffel4 g y σ α β) (spacetimePoint4 t q) =
        pderiv4 μ (fun y => christoffel4 g y σ α β) (spacetimePoint4 0 q) := by
    intro q hq t μ σ α β
    refine pderiv4_spacetimePoint4_eq_of_time_indep hW ?_
      (fun r hr s => hchris_eq r hr s σ α β) hq t μ
    intro r hr
    have h0r : spacetimePoint4 0 r ∈ stationaryCylinder4 W := by
      simpa [stationaryCylinder4] using hr
    exact (((hchris_cd σ α β).contDiffAt (hU_open.mem_nhds h0r)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hriem_eq : ∀ q ∈ W, ∀ t : ℝ, ∀ a b c d : Fin 4,
      riemannLow4 g (spacetimePoint4 t q) a b c d =
        riemannLow4 g (spacetimePoint4 0 q) a b c d := by
    intro q hq t a b c d
    unfold riemannLow4 riemann4
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hg_eq q hq t, hdchris_eq q hq t c σ d b, hdchris_eq q hq t d σ c b]
    congr 2
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hchris_eq q hq t σ c τ, hchris_eq q hq t τ d b,
        hchris_eq q hq t σ d τ, hchris_eq q hq t τ c b]
  exact ⟨hg_eq, hginv_eq, hchris_eq, hriem_eq⟩

/-- Chain rule along a spatial curve `γ : ℝ → Vec3` in `W` for any time-independent function `h`
on `stationaryCylinder4 W`: if `dγ^i/ds(s₀) = L_val^{i+1}`, then
`d/ds [h(0, γ(s))]|_{s=s₀} = ∑_{μ=0}^3 L_val^μ ∂_μ h(t, γ(s₀))` for every `t ∈ ℝ`
(even when `L_val 0 ≠ 0`, since `∂₀ h = 0`). -/
private lemma hasDerivAt_fiber_of_time_indep
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_eq : ∀ q ∈ W, ∀ τ : ℝ, h (spacetimePoint4 τ q) = h (spacetimePoint4 0 q))
    {γ : ℝ → Vec3} {s₀ : ℝ} (hγ_mem : γ s₀ ∈ W)
    {L_val : Vec4}
    (hγ_deriv : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (L_val i.succ) s₀)
    (t : ℝ) (hh_diff : DifferentiableAt ℝ h (spacetimePoint4 t (γ s₀))) :
    HasDerivAt (fun s => h (spacetimePoint4 0 (γ s)))
      (∑ μ : Fin 4, L_val μ * pderiv4 μ h (spacetimePoint4 t (γ s₀))) s₀ := by
  have hγ_cont : ContinuousAt γ s₀ :=
    continuousAt_pi.mpr fun i => (hγ_deriv i).continuousAt
  have hev : (fun s => h (spacetimePoint4 0 (γ s))) =ᶠ[nhds s₀]
      (fun s => h (spacetimePoint4 t (γ s))) := by
    filter_upwards [hγ_cont.preimage_mem_nhds (hW.mem_nhds hγ_mem)] with s hs
    exact (hh_eq (γ s) hs t).symm
  have hcurve : ∀ α : Fin 4,
      HasDerivAt (fun s => spacetimePoint4 t (γ s) α)
        (if h0 : α = 0 then 0 else L_val α) s₀ := by
    intro α
    refine Fin.cases ?_ ?_ α
    · simpa [spacetimePoint4] using hasDerivAt_const s₀ t
    · intro i
      simpa [spacetimePoint4] using hγ_deriv i
  have hcomp := hasDerivAt_comp_vec4_curve hh_diff hcurve
  have hp0 : pderiv4 0 h (spacetimePoint4 t (γ s₀)) = 0 :=
    pderiv4_zero_of_time_indep hh_eq (by simpa [stationaryCylinder4] using hγ_mem)
  have hsum_eq :
      (∑ α : Fin 4, (if h0 : α = 0 then (0 : ℝ) else L_val α) *
        pderiv4 α h (spacetimePoint4 t (γ s₀))) =
      ∑ μ : Fin 4, L_val μ * pderiv4 μ h (spacetimePoint4 t (γ s₀)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h0 : α = 0
    · subst h0; simp [hp0]
    · simp [h0]
  rw [hsum_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

private lemma stationaryCylinder4_mono {A B : Set Vec3} (h : A ⊆ B) :
    stationaryCylinder4 A ⊆ stationaryCylinder4 B :=
  fun _ hx => h hx

private def complIdx1 (i : Fin 3) : Fin 3 :=
  match i with | 0 => 1 | 1 => 0 | 2 => 0

private def complIdx2 (i : Fin 3) : Fin 3 :=
  match i with | 0 => 2 | 1 => 2 | 2 => 1

private lemma complIdx_ne (i : Fin 3) :
    complIdx1 i ≠ complIdx2 i ∧ complIdx1 i ≠ i ∧ complIdx2 i ≠ i := by
  fin_cases i <;> decide

private def mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : Vec3 :=
  fun k => match k with | 0 => y 0 | 1 => y 1 | 2 => s

private def projFlowY (z : Vec3) : (Fin 2 → ℝ) :=
  fun j => match j with | 0 => z 0 | 1 => z 1

private lemma mkFlowZ_eta (z : Vec3) : mkFlowZ (projFlowY z) (z 2) = z := by
  ext k; fin_cases k <;> rfl

private lemma projFlowY_mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : projFlowY (mkFlowZ y s) = y := by
  ext j; fin_cases j <;> rfl

private lemma contDiff_mkFlowZ :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => mkFlowZ p.1 p.2) := by
  rw [contDiff_pi]; intro k; fin_cases k
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact contDiff_snd

private lemma contDiff_projFlowY : ContDiff ℝ (⊤ : ℕ∞) projFlowY := by
  rw [contDiff_pi]; intro j; fin_cases j
  · exact (coordCLM3 0).contDiff
  · exact (coordCLM3 1).contDiff

/-- Step 2A-1: Construct a local `T`-invariant transverse geodesic flowbox `(V_q', Ψ, G, L_all)`
around `q₀ ∈ V_f` such that `D_{L_all} L_all = 0` and `s ↦ f(0, Ψ(mkFlowZ y s))` is strictly
increasing on `Ioo (-δ₁) δ₁` for every `y ∈ ball 0 r_y1`. -/
private lemma exists_stationary_transverse_geodesic_flowbox
    {W_amb V_f : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hV_f_sub : V_f ⊆ W_amb)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0) :
    ∃ (V_q' : Set Vec3) (Ψ G : Vec3 → Vec3) (L_all : VecField4) (r_y1 δ₁ : ℝ),
      IsOpen V_q' ∧ q₀ ∈ V_q' ∧ V_q' ⊆ V_f ∧
      0 < r_y1 ∧ 0 < δ₁ ∧
      Ψ 0 = q₀ ∧ G q₀ = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G V_q' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        Ψ (mkFlowZ y s) ∈ V_q' ∧ G (Ψ (mkFlowZ y s)) = mkFlowZ y s) ∧
      (∀ q ∈ V_q', Ψ (G q) = q) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q')) ∧
      (∀ q : Vec3, ∀ t : ℝ, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        ∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
          (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
        StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁)) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L_all (spacetimePoint4 0 q₀)) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_Vf : p₀ ∈ stationaryCylinder4 V_f := by simpa [p₀, stationaryCylinder4] using hq₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hp0_f : pderiv4 0 f p₀ = 0 := pderiv4_zero_of_time_indep hf_time hp₀_Vf
  have hex_i0 : ∃ i₀ : Fin 3, pderiv4 i₀.succ f p₀ ≠ 0 := by
    rcases hf_grad with ⟨μ, hμ⟩
    refine Fin.cases (fun h0 => absurd hp0_f h0) (fun i hi => ⟨i, hi⟩) μ hμ
  obtain ⟨i₀, hi₀_ne⟩ := hex_i0
  let a₀ : ℝ := pderiv4 i₀.succ f p₀
  have ha₀_abs_pos : 0 < |a₀| := abs_pos.mpr hi₀_ne
  let sgn₀ : ℝ := if 0 < a₀ then 1 else -1
  have hsgn₀_mul : sgn₀ * pderiv4 i₀.succ f p₀ = |a₀| := by
    change sgn₀ * a₀ = |a₀|
    dsimp [sgn₀]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hi₀_ne)]
  have hsgn₀_ne : sgn₀ ≠ 0 := by dsimp [sgn₀]; split_ifs <;> norm_num
  let v₀ : Vec4 := sgn₀ • basisVec4 i₀.succ
  let j₁ : Fin 3 := complIdx1 i₀
  let j₂ : Fin 3 := complIdx2 i₀
  have hj_ne : j₁ ≠ j₂ ∧ j₁ ≠ i₀ ∧ j₂ ≠ i₀ := complIdx_ne i₀
  let Ω_geo : Set (Vec3 × Vec4) := V_f ×ˢ (univ : Set Vec4)
  have hΩ_geo_open : IsOpen Ω_geo := hV_f.prod isOpen_univ
  let F_geo : Vec3 × Vec4 → Vec3 × Vec4 :=
    fun r =>
      (spatialProj4 r.2,
       fun σ => -∑ α : Fin 4, ∑ β : Fin 4,
         christoffel4 g (spacetimePoint4 0 r.1) σ α β * r.2 α * r.2 β)
  have hF_geo_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_geo Ω_geo := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => spatialProj4 r.2) Ω_geo :=
      (contDiff_spatialProj4.comp contDiff_snd).contDiffOn
    have hsp_maps : MapsTo (fun r : Vec3 × Vec4 => spacetimePoint4 0 r.1)
        Ω_geo (stationaryCylinder4 W_amb) :=
      fun r hr => by simpa [stationaryCylinder4] using hV_f_sub hr.1
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun r : Vec3 × Vec4 => fun σ : Fin 4 =>
          -∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (spacetimePoint4 0 r.1) σ α β * r.2 α * r.2 β) Ω_geo := by
      rw [contDiffOn_pi]; intro σ
      refine ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_)
      have hc : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun r : Vec3 × Vec4 => christoffel4 g (spacetimePoint4 0 r.1) σ α β) Ω_geo :=
        (contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ α β).comp
          (contDiff_spacetimePoint4_zero.comp contDiff_fst).contDiffOn hsp_maps
      have hvα : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => r.2 α) Ω_geo :=
        ((coordCLM4 α).contDiff.comp contDiff_snd).contDiffOn
      have hvβ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => r.2 β) Ω_geo :=
        ((coordCLM4 β).contDiff.comp contDiff_snd).contDiffOn
      exact (hc.mul hvα).mul hvβ
    exact h1.prodMk h2
  obtain ⟨r_geo, ε_geo, ψ_geo, hr_geo, hε_geo, _, hψ_geo_cd, hψ_geo0, hψ_geo_ode⟩ :=
    exists_smooth_ode_flow hΩ_geo_open hF_geo_cd (q₀, v₀) ⟨hq₀, trivial⟩
  let q_plane : Vec3 → Vec3 := fun z => q₀ + z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂
  let r_z0 : ℝ := min (r_geo / 4) ε_geo
  have hr_z0_pos : 0 < r_z0 := lt_min (by positivity) hε_geo
  let U_z : Set Vec3 := ball (0 : Vec3) r_z0
  have hq_plane_ball : ∀ z ∈ U_z, (q_plane z, v₀) ∈ ball (q₀, v₀) r_geo := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, dist_self]
    have hz_norm : ‖z‖ < r_geo / 4 :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_left _ _)
    have hq_dist : dist (q_plane z) q₀ < r_geo := by
      rw [dist_eq_norm]
      have hsub : q_plane z - q₀ = z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂ := by
        dsimp [q_plane]; abel
      rw [hsub]
      have hb1 : ‖basisVec3 j₁‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simp only [basisVec3, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hb2 : ‖basisVec3 j₂‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simp only [basisVec3, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hz0 : |z 0| < r_geo / 4 := lt_of_le_of_lt (norm_le_pi_norm z 0) hz_norm
      have hz1 : |z 1| < r_geo / 4 := lt_of_le_of_lt (norm_le_pi_norm z 1) hz_norm
      calc
        ‖z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂‖
          ≤ ‖z 0 • basisVec3 j₁‖ + ‖z 1 • basisVec3 j₂‖ := norm_add_le _ _
        _ = |z 0| * ‖basisVec3 j₁‖ + |z 1| * ‖basisVec3 j₂‖ := by simp [norm_smul]
        _ ≤ |z 0| * 1 + |z 1| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
        _ < r_geo := by linarith
    exact max_lt hq_dist hr_geo
  have hz2_Ioo : ∀ z ∈ U_z, z 2 ∈ Ioo (-ε_geo) ε_geo := by
    intro z hz
    have hz_norm : ‖z‖ < ε_geo :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_right _ _)
    exact abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm z 2) hz_norm)
  let arg_geo : Vec3 → (Vec3 × Vec4) × ℝ := fun z => ((q_plane z, v₀), z 2)
  have harg_geo_cd : ContDiff ℝ (⊤ : ℕ∞) arg_geo := by
    have hqp : ContDiff ℝ (⊤ : ℕ∞) q_plane :=
      ((contDiff_const.add ((coordCLM3 0).contDiff.smul contDiff_const)).add
        ((coordCLM3 1).contDiff.smul contDiff_const))
    exact (hqp.prodMk contDiff_const).prodMk (coordCLM3 2).contDiff
  have harg_geo_maps : MapsTo arg_geo U_z (ball (q₀, v₀) r_geo ×ˢ Ioo (-ε_geo) ε_geo) :=
    fun z hz => ⟨hq_plane_ball z hz, hz2_Ioo z hz⟩
  let Flow_z : Vec3 → Vec3 × Vec4 := fun z => (uncurry ψ_geo) (arg_geo z)
  have hFlow_z_cd : ContDiffOn ℝ (⊤ : ℕ∞) Flow_z U_z :=
    hψ_geo_cd.comp harg_geo_cd.contDiffOn harg_geo_maps
  let Ψ : Vec3 → Vec3 := fun z => (Flow_z z).1
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U_z := contDiff_fst.comp_contDiffOn hFlow_z_cd
  have h0_Uz : (0 : Vec3) ∈ U_z := mem_ball_self hr_z0_pos
  have hΨ0 : Ψ 0 = q₀ := by
    have hqp0 : q_plane 0 = q₀ := by simp [q_plane]
    change (ψ_geo (q_plane 0, v₀) ((0 : Vec3) 2)).1 = q₀
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hqp0, hz20, hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
  have hΨ_maps_Vf : MapsTo Ψ U_z V_f :=
    fun z hz => (hψ_geo_ode (q_plane z, v₀) (hq_plane_ball z hz) (z 2) (hz2_Ioo z hz)).1.1
  have hΨ_diff0 : DifferentiableAt ℝ Ψ 0 :=
    ((hΨ_cd.contDiffAt (isOpen_ball.mem_nhds h0_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hfd_b0 : fderiv ℝ Ψ 0 (basisVec3 0) = basisVec3 j₁ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 0) (basisVec3 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 0)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 0 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 0) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : (fun t : ℝ => q₀ + t • basisVec3 j₁) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 0) := by
      have hcont : ContinuousAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 0) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0_nhds : U_z ∈ nhds ((0 : Vec3) + (0 : ℝ) • basisVec3 0) := by
        rw [h0_pt]; exact isOpen_ball.mem_nhds h0_Uz
      filter_upwards [hcont.preimage_mem_nhds h0_nhds] with t ht
      have ht2 : ((0 : Vec3) + t • basisVec3 0) 2 = 0 := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 0) = q₀ + t • basisVec3 j₁ := by
        simp [q_plane, basisVec3]
      change q₀ + t • basisVec3 j₁ =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 0), v₀) (((0 : Vec3) + t • basisVec3 0) 2)).1
      rw [ht2, hψ_geo0 _ (hq_plane_ball _ ht), hqp_t]
    have hexact : HasDerivAt (fun t : ℝ => q₀ + t • basisVec3 j₁) (basisVec3 j₁) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 j₁)).const_add q₀
    exact (hcomp.congr_of_eventuallyEq hev).unique hexact
  have hfd_b1 : fderiv ℝ Ψ 0 (basisVec3 1) = basisVec3 j₂ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 1) (basisVec3 1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 1)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 1 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 1) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : (fun t : ℝ => q₀ + t • basisVec3 j₂) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 1) := by
      have hcont : ContinuousAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 1) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0_nhds : U_z ∈ nhds ((0 : Vec3) + (0 : ℝ) • basisVec3 1) := by
        rw [h0_pt]; exact isOpen_ball.mem_nhds h0_Uz
      filter_upwards [hcont.preimage_mem_nhds h0_nhds] with t ht
      have ht2 : ((0 : Vec3) + t • basisVec3 1) 2 = 0 := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 1) = q₀ + t • basisVec3 j₂ := by
        simp [q_plane, basisVec3]
      change q₀ + t • basisVec3 j₂ =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 1), v₀) (((0 : Vec3) + t • basisVec3 1) 2)).1
      rw [ht2, hψ_geo0 _ (hq_plane_ball _ ht), hqp_t]
    have hexact : HasDerivAt (fun t : ℝ => q₀ + t • basisVec3 j₂) (basisVec3 j₂) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 j₂)).const_add q₀
    exact (hcomp.congr_of_eventuallyEq hev).unique hexact
  have hfd_b2 : fderiv ℝ Ψ 0 (basisVec3 2) = sgn₀ • basisVec3 i₀ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 2) (basisVec3 2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 2)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 2 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 2) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : ((ContinuousLinearMap.fst ℝ Vec3 Vec4) ∘ ψ_geo (q₀, v₀)) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 2) := by
      refine Filter.Eventually.of_forall fun t => ?_
      have ht2 : ((0 : Vec3) + t • basisVec3 2) 2 = t := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 2) = q₀ := by simp [q_plane, basisVec3]
      change (ψ_geo (q₀, v₀) t).1 =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 2), v₀) (((0 : Vec3) + t • basisVec3 2) 2)).1
      rw [ht2, hqp_t]
    have hode0 :=
      (ContinuousLinearMap.fst ℝ Vec3 Vec4).hasFDerivAt.comp_hasDerivAt 0
        (hψ_geo_ode (q₀, v₀) (mem_ball_self hr_geo) 0 ⟨by linarith, by linarith⟩).2
    have hF0 : (ContinuousLinearMap.fst ℝ Vec3 Vec4) (F_geo (ψ_geo (q₀, v₀) 0)) =
        sgn₀ • basisVec3 i₀ := by
      rw [hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
      ext k; simp [F_geo, v₀, spatialProj4, basisVec4, basisVec3]
    rw [hF0] at hode0
    exact (hcomp.congr_of_eventuallyEq hev).unique hode0
  have hdet_Ψ : ((fderiv ℝ Ψ 0 : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    refine det_clm3_ne_zero_of_ker_trivial (fderiv ℝ Ψ 0) ?_
    intro w hw
    have hw_sum : w = w 0 • basisVec3 0 + w 1 • basisVec3 1 + w 2 • basisVec3 2 := by
      have hs := vec3_eq_sum_basisVec3 w
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have himg : fderiv ℝ Ψ 0 w =
        w 0 • basisVec3 j₁ + w 1 • basisVec3 j₂ + (w 2 * sgn₀) • basisVec3 i₀ := by
      conv_lhs => rw [hw_sum]
      simp only [map_add, map_smul, hfd_b0, hfd_b1, hfd_b2, smul_smul]
    rw [hw] at himg
    have hj1_val := congr_fun himg.symm j₁
    have hj2_val := congr_fun himg.symm j₂
    have hi0_val := congr_fun himg.symm i₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, basisVec3, smul_eq_mul,
      hj_ne.1, hj_ne.2.1, hj_ne.2.2, Ne.symm hj_ne.1, Ne.symm hj_ne.2.1, Ne.symm hj_ne.2.2,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hj1_val hj2_val hi0_val
    have hw2 : w 2 = 0 := (mul_eq_zero.mp hi0_val).resolve_right hsgn₀_ne
    ext k; fin_cases k
    · exact hj1_val
    · exact hj2_val
    · exact hw2
  obtain ⟨U_z', V_q', G, hU_z'_open, h0_Uz', hU_z'_sub, hV_q'_open, _,
      hG_cd, hΨ_maps', hG_maps', hGΨ, hΨG⟩ :=
    exists_smooth_local_inverse3 isOpen_ball hΨ_cd h0_Uz hdet_Ψ
  have hVq'_sub_Vf : V_q' ⊆ V_f := by
    intro q hq; rw [← hΨG q hq]; exact hΨ_maps_Vf (hU_z'_sub (hG_maps' hq))
  have hq0_Vq' : q₀ ∈ V_q' := by rw [← hΨ0]; exact hΨ_maps' h0_Uz'
  have hGq0 : G q₀ = 0 := by rw [← hΨ0]; exact hGΨ 0 h0_Uz'
  let L_all : VecField4 := fun x => (Flow_z (G (spatialProj4 x))).2
  have hL_all_time : ∀ q : Vec3, ∀ t : ℝ,
      L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q) := fun _ _ => rfl
  have hG_sp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => G (spatialProj4 x))
      (stationaryCylinder4 V_q') :=
    hG_cd.comp contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
  have hL_all_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q') := by
    intro μ
    have hFl : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => Flow_z (G (spatialProj4 x)))
        (stationaryCylinder4 V_q') :=
      hFlow_z_cd.comp hG_sp_cd (fun _ hx => hU_z'_sub (hG_maps' hx))
    exact (((coordCLM4 μ).contDiff.comp contDiff_snd).comp_contDiffOn hFl).congr fun _ _ => rfl
  have hΨ_s_deriv : ∀ (y : Fin 2 → ℝ) (s : ℝ), mkFlowZ y s ∈ U_z' →
      (∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
        (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ σ : Fin 4, HasDerivAt (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) σ)
        (-∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (spacetimePoint4 0 (Ψ (mkFlowZ y s))) σ α β *
            L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) α *
            L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) β) s) := by
    intro y s hzs
    have hzs_Uz : mkFlowZ y s ∈ U_z := hU_z'_sub hzs
    let q_init := (q_plane (mkFlowZ y 0), v₀)
    have hqp_indep : ∀ τ : ℝ, q_plane (mkFlowZ y τ) = q_plane (mkFlowZ y 0) := by
      intro τ; simp [q_plane, mkFlowZ]
    have hq_ball : q_init ∈ ball (q₀, v₀) r_geo := by
      have := hq_plane_ball (mkFlowZ y s) hzs_Uz; rwa [hqp_indep s] at this
    have hs_Ioo : s ∈ Ioo (-ε_geo) ε_geo := by
      simpa [mkFlowZ] using hz2_Ioo (mkFlowZ y s) hzs_Uz
    have hode := (hψ_geo_ode q_init hq_ball s hs_Ioo).2
    have hΨ_eq_all : ∀ τ : ℝ, Ψ (mkFlowZ y τ) = (ψ_geo q_init τ).1 := by
      intro τ
      change (ψ_geo (q_plane (mkFlowZ y τ), v₀) τ).1 = (ψ_geo q_init τ).1
      rw [hqp_indep τ]
    have hL_eq_ev : (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ)))) =ᶠ[nhds s]
        (fun τ => (ψ_geo q_init τ).2) := by
      have hmk_cont : Continuous (fun τ : ℝ => mkFlowZ y τ) :=
        contDiff_mkFlowZ.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [hmk_cont.continuousAt.preimage_mem_nhds (hU_z'_open.mem_nhds hzs)]
        with τ hτ
      have hsp : spatialProj4 (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) = Ψ (mkFlowZ y τ) :=
        spatialProj4_spacetimePoint4 0 _
      dsimp only [L_all]
      rw [hsp, hGΨ (mkFlowZ y τ) hτ]
      change (ψ_geo (q_plane (mkFlowZ y τ), v₀) τ).2 = (ψ_geo q_init τ).2
      rw [hqp_indep τ]
    have hLs : L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) = (ψ_geo q_init s).2 :=
      hL_eq_ev.self_of_nhds
    constructor
    · intro i
      have hi : HasDerivAt (fun τ => (ψ_geo q_init τ).1 i) ((F_geo (ψ_geo q_init s)).1 i) s :=
        ((coordCLM3 i).comp (ContinuousLinearMap.fst ℝ Vec3 Vec4)).hasFDerivAt.comp_hasDerivAt
          s hode
      simp only [← hΨ_eq_all] at hi
      have hFi : (F_geo (ψ_geo q_init s)).1 i =
          L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ := by
        dsimp [F_geo, spatialProj4]; rw [hLs]
      rwa [hFi] at hi
    · intro σ
      have hσ : HasDerivAt (fun τ => (ψ_geo q_init τ).2 σ) ((F_geo (ψ_geo q_init s)).2 σ) s :=
        ((coordCLM4 σ).comp (ContinuousLinearMap.snd ℝ Vec3 Vec4)).hasFDerivAt.comp_hasDerivAt
          s hode
      have hσ' : HasDerivAt (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) σ)
          ((F_geo (ψ_geo q_init s)).2 σ) s :=
        hσ.congr_of_eventuallyEq (hL_eq_ev.fun_comp (fun v : Vec4 => v σ))
      have hFσ : (F_geo (ψ_geo q_init s)).2 σ =
          -∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (spacetimePoint4 0 (Ψ (mkFlowZ y s))) σ α β *
              L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) α *
              L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) β := by
        dsimp [F_geo]; rw [← hΨ_eq_all s, ← hLs]
      rwa [hFσ] at hσ'
  have hL_all_geod : ∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0 := by
    intro x hx
    let q := spatialProj4 x
    have hq_Vq' : q ∈ V_q' := hx
    let z := G q
    have hz_Uz' : z ∈ U_z' := hG_maps' hq_Vq'
    have hΨz : Ψ z = q := hΨG q hq_Vq'
    have hmk_z : mkFlowZ (projFlowY z) (z 2) ∈ U_z' := by rwa [mkFlowZ_eta z]
    obtain ⟨hγ_d, hL_d⟩ := hΨ_s_deriv (projFlowY z) (z 2) hmk_z
    ext σ
    have hU_Vq'_open : IsOpen (stationaryCylinder4 V_q') := isOpen_stationaryCylinder4 hV_q'_open
    have hx_eq : x = spacetimePoint4 (x 0) (Ψ (mkFlowZ (projFlowY z) (z 2))) := by
      rw [mkFlowZ_eta z, hΨz]; exact (spacetimePoint4_eta x).symm
    have hL_diff : DifferentiableAt ℝ (fun w => L_all w σ)
        (spacetimePoint4 (x 0) (Ψ (mkFlowZ (projFlowY z) (z 2)))) := by
      rw [← hx_eq]
      exact (((hL_all_cd σ).contDiffAt (hU_Vq'_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hchain := hasDerivAt_fiber_of_time_indep hV_q'_open
      (fun r _ τ => congr_fun (hL_all_time r τ) σ)
      (by rw [mkFlowZ_eta z, hΨz]; exact hq_Vq')
      hγ_d (x 0) hL_diff
    have heq_d := hchain.unique (hL_d σ)
    rw [mkFlowZ_eta z, hΨz] at heq_d
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    unfold covDerivVec4 covDerivAlongVec4
    simp only [Pi.zero_apply]
    rw [hxt, hL_all_time q (x 0), heq_d]
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_Vq')
    simp_rw [hchris_time q hq_amb (x 0)]
    simp only [Fin.sum_univ_four]
    ring
  have hLf0 : dirDeriv4 f p₀ (L_all p₀) = |a₀| := by
    have hLp0 : L_all p₀ = v₀ := by
      have hsp0 : spatialProj4 p₀ = q₀ := spatialProj4_spacetimePoint4 0 q₀
      have hqp0 : q_plane 0 = q₀ := by simp [q_plane]
      have hz20 : ((0 : Vec3) 2) = 0 := rfl
      dsimp [L_all]
      rw [hsp0, hGq0]
      change (ψ_geo (q_plane 0, v₀) ((0 : Vec3) 2)).2 = v₀
      rw [hqp0, hz20, hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
    rw [hLp0]
    unfold dirDeriv4
    simp only [v₀, Pi.smul_apply, basisVec4, smul_eq_mul]
    rw [Finset.sum_eq_single i₀.succ]
    · simp; exact hsgn₀_mul
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Lf_q : Vec3 → ℝ := fun q => dirDeriv4 f (spacetimePoint4 0 q) (L_all (spacetimePoint4 0 q))
  have hLf_q_cont : ContinuousOn Lf_q V_q' := by
    unfold Lf_q dirDeriv4
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have hLm : ContinuousOn (fun q => L_all (spacetimePoint4 0 q) μ) V_q' :=
      (hL_all_cd μ).continuousOn.comp contDiff_spacetimePoint4_zero.continuous.continuousOn
        (fun _ hq => by simpa [stationaryCylinder4] using hq)
    have hfm : ContinuousOn (fun q => pderiv4 μ f (spacetimePoint4 0 q)) V_q' :=
      (contDiffOn_pderiv4_top μ hUV_open hf_cd).continuousOn.comp
        contDiff_spacetimePoint4_zero.continuous.continuousOn
        (fun _ hq => by simpa [stationaryCylinder4] using hVq'_sub_Vf hq)
    exact hLm.mul hfm
  let U_z'' : Set Vec3 := {z ∈ U_z' | |a₀| / 2 < Lf_q (Ψ z)}
  have hU_z''_open : IsOpen U_z'' := by
    have hcont : ContinuousOn (fun z => Lf_q (Ψ z)) U_z' :=
      hLf_q_cont.comp (hΨ_cd.continuousOn.mono hU_z'_sub) hΨ_maps'
    exact hcont.isOpen_inter_preimage hU_z'_open isOpen_Ioi
  have h0_Uz'' : (0 : Vec3) ∈ U_z'' := by
    refine ⟨h0_Uz', ?_⟩
    rw [hΨ0]; change |a₀| / 2 < dirDeriv4 f p₀ (L_all p₀); rw [hLf0]; linarith
  obtain ⟨r_box, hr_box_pos, hball_Uz''⟩ := Metric.isOpen_iff.mp hU_z''_open 0 h0_Uz''
  let r_y1 : ℝ := r_box / 2
  let δ₁ : ℝ := r_box / 2
  have hr_y1_pos : 0 < r_y1 := half_pos hr_box_pos
  have hδ₁_pos : 0 < δ₁ := half_pos hr_box_pos
  have hmkZ_in_Uz'' : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      mkFlowZ y s ∈ U_z'' := by
    intro y hy s hs
    apply hball_Uz''
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr_box_pos]
    intro k
    have hy_norm : ‖y‖ < r_box / 2 := mem_ball_zero_iff.mp hy
    fin_cases k
    · exact lt_trans (lt_of_le_of_lt (norm_le_pi_norm y 0) hy_norm) (half_lt_self hr_box_pos)
    · exact lt_trans (lt_of_le_of_lt (norm_le_pi_norm y 1) hy_norm) (half_lt_self hr_box_pos)
    · exact lt_trans (abs_lt.mpr hs) (half_lt_self hr_box_pos)
  have hf_strict_mono : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
      StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁) := by
    intro y hy
    have hf_s : ∀ s ∈ Ioo (-δ₁) δ₁,
        HasDerivAt (fun τ => f (spacetimePoint4 0 (Ψ (mkFlowZ y τ))))
          (Lf_q (Ψ (mkFlowZ y s))) s ∧
        |a₀| / 2 < Lf_q (Ψ (mkFlowZ y s)) := by
      intro s hs
      have hzs'' := hmkZ_in_Uz'' y hy s hs
      obtain ⟨hγ_d, _⟩ := hΨ_s_deriv y s hzs''.1
      have hq_Vf : Ψ (mkFlowZ y s) ∈ V_f := hVq'_sub_Vf (hΨ_maps' hzs''.1)
      have hf_diff : DifferentiableAt ℝ f (spacetimePoint4 0 (Ψ (mkFlowZ y s))) :=
        ((hf_cd.contDiffAt (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).of_le
          (by simp)).differentiableAt one_ne_zero
      exact ⟨hasDerivAt_fiber_of_time_indep hV_f hf_time hq_Vf hγ_d 0 hf_diff, hzs''.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₁) δ₁) ?_ ?_
    · intro s hs
      exact (hf_s s hs).1.differentiableAt.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hf_s s hs).1.deriv]
      exact lt_trans (half_pos ha₀_abs_pos) (hf_s s hs).2
  have hq_box_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
    (hΨ_cd.mono hU_z'_sub).comp contDiff_mkFlowZ.contDiffOn
      (fun p hp => (hmkZ_in_Uz'' p.1 hp.1 p.2 hp.2).1)
  refine ⟨V_q', Ψ, G, L_all, r_y1, δ₁, hV_q'_open, hq0_Vq', hVq'_sub_Vf,
    hr_y1_pos, hδ₁_pos, hΨ0, hGq0, hG_cd, hq_box_cd,
    fun y hy s hs => ⟨hΨ_maps' (hmkZ_in_Uz'' y hy s hs).1, hGΨ _ (hmkZ_in_Uz'' y hy s hs).1⟩,
    hΨG, hL_all_cd, hL_all_time, hL_all_geod,
    fun y hy s hs => (hΨ_s_deriv y s (hmkZ_in_Uz'' y hy s hs).1).1,
    hf_strict_mono,
    by
      have h0p := h0_Uz''.2
      rw [hΨ0] at h0p
      exact lt_trans (half_pos ha₀_abs_pos) h0p⟩

private lemma raise_covectorLower4_eq {g : Sym2Field4} {X : VecField4} {x : Vec4}
    (hdet : (g x).det ≠ 0) (ρ : Fin 4) :
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * covectorLower4 g X x ν = X x ρ := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hmul := Matrix.nonsing_inv_mul (g x) hu
  unfold covectorLower4
  calc
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * (∑ σ : Fin 4, g x ν σ * X x σ)
      = ∑ σ : Fin 4, (((g x)⁻¹ * g x) ρ σ) * X x σ := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
    _ = X x ρ := by rw [hmul]; simp [Matrix.one_apply]

private lemma geod_second_covDeriv_comb4
    (L : Vec4) (dL : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → ℝ) (dF : Fin 4 → Fin 4 → ℝ) (μ : Fin 4)
    (hgeod : ∀ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) =
      -∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) :
    (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) -
      (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
    ∑ α : Fin 4, ∑ β : Fin 4, L α * L β *
      (dF α β - ∑ τ : Fin 4, (Γ τ α β * F τ μ + Γ τ α μ * F β τ)) := by
  have h1 : (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) =
      (∑ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) * F τ μ) +
      (∑ α : Fin 4, ∑ β : Fin 4, L α * L β * dF α β) := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [h1]
  simp_rw [hgeod]
  have h2 : (∑ τ : Fin 4, (-∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) * F τ μ) =
      -∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4, L α * L β * (Γ τ α β * F τ μ) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by ring
  have h3 : (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4, L α * L β * (Γ τ α μ * F β τ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [h2, h3]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring

/-- Step 2A-2: Solve the `m = 8` Jacobi linear ODE system along the transverse geodesic flowbox to
extend `Z_neg` smoothly to `Z_ext1` on `stationaryCylinder4 W_loc1` satisfying `IK 2013` `(2.3)` and
`Z_ext1 = Z_neg` on `{f < f(0, q₀)}`. -/
private lemma exists_jacobi_killing_candidate_on_flowbox
    {W_amb V_f W_neg V_q' : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg) (hV_q' : IsOpen V_q')
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f) (hVq'_sub_Vf : V_q' ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq0_Vq' : q₀ ∈ V_q')
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_neg, lieBracket4 stationaryVec4 Z_neg x = 0)
    {Ψ G : Vec3 → Vec3} {L_all : VecField4} {r_y1 δ₁ : ℝ}
    (hr_y1_pos : 0 < r_y1) (hδ₁_pos : 0 < δ₁)
    (hΨ0 : Ψ 0 = q₀) (hGq0 : G q₀ = 0)
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G V_q')
    (hq_box_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁))
    (hΨG_box : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      Ψ (mkFlowZ y s) ∈ V_q' ∧ G (Ψ (mkFlowZ y s)) = mkFlowZ y s)
    (hΨG : ∀ q ∈ V_q', Ψ (G q) = q)
    (hL_all_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q'))
    (hL_all_time : ∀ q : Vec3, ∀ t : ℝ, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q))
    (hL_all_geod : ∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0)
    (hΨ_s_deriv : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      ∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
        (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s)
    (hf_strict_mono : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
      StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁)) :
    ∃ (r_y_mid δ_ode1 : ℝ) (W_loc1 : Set Vec3) (Z_ext1 : VecField4),
      0 < r_y_mid ∧ r_y_mid ≤ r_y1 ∧ 0 < δ_ode1 ∧ δ_ode1 < δ₁ ∧
      W_loc1 = {q ∈ V_q' | (projFlowY (G q), G q 2) ∈
        ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1} ∧
      IsOpen W_loc1 ∧ q₀ ∈ W_loc1 ∧ W_loc1 ⊆ V_q' ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext1 x μ) (stationaryCylinder4 W_loc1)) ∧
      (∀ q ∈ W_loc1, ∀ t : ℝ, Z_ext1 (spacetimePoint4 t q) = Z_ext1 (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc1,
        f x < f (spacetimePoint4 0 q₀) → Z_ext1 x = Z_neg x) ∧
      (∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, L_all x α * L_all x β * covDeriv2Covec4 g Z_ext1 x α β μ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 x ρ) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hUW_neg_open : IsOpen (stationaryCylinder4 W_neg) := isOpen_stationaryCylinder4 hW_neg
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨hg_time, hginv_time, hchris_time, hriem_time⟩ :=
    stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  let e8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let q_box : (Fin 2 → ℝ) × ℝ → Vec3 := fun p => Ψ (mkFlowZ p.1 p.2)
  have hq_box_maps_Vq' : MapsTo q_box (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) V_q' :=
    fun p hp => (hΨG_box p.1 hp.1 p.2 hp.2).1
  have hq_box_maps_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) (stationaryCylinder4 W_amb) :=
    fun _ hp => by simpa [stationaryCylinder4] using hV_f_sub (hVq'_sub_Vf (hq_box_maps_Vq' hp))
  let A_jac : (Fin 2 → ℝ) × ℝ → Fin 8 → Fin 8 → ℝ :=
    fun p i j =>
      let x := spacetimePoint4 0 (q_box p)
      match e8.symm i, e8.symm j with
      | Sum.inl μ, Sum.inl ν => ∑ β : Fin 4, L_all x β * christoffel4 g x ν β μ
      | Sum.inl μ, Sum.inr ν => if ν = μ then 1 else 0
      | Sum.inr μ, Sum.inl ν =>
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν
      | Sum.inr μ, Sum.inr ν => ∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ
  have hA_jac_cd : ∀ i j : Fin 8,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_jac p i j)
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) := by
    intro i j
    have hx_Vq' : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
      contDiff_spacetimePoint4_zero.comp_contDiffOn hq_box_cd
    have hx_maps_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) (stationaryCylinder4 V_q') :=
      fun _ hp => by simpa [stationaryCylinder4] using hq_box_maps_Vq' hp
    dsimp only [A_jac]
    cases e8.symm i with
    | inl μ =>
      cases e8.symm j with
      | inl ν =>
        dsimp only
        exact ContDiffOn.sum fun β _ =>
          ((hL_all_cd β).comp hx_Vq' hx_maps_Vq').mul
            ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ν β μ).comp
              hx_Vq' hq_box_maps_amb)
      | inr ν => dsimp only; exact contDiffOn_const
    | inr μ =>
      cases e8.symm j with
      | inl ν =>
        dsimp only
        exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ContDiffOn.sum fun ρ _ =>
          ((((hL_all_cd α).comp hx_Vq' hx_maps_Vq').mul
            ((hL_all_cd β).comp hx_Vq' hx_maps_Vq')).mul
            ((contDiffOn_riemannLow4 hUW_amb_open hg.smooth hdet_amb μ β α ρ).comp
              hx_Vq' hq_box_maps_amb)).mul
            ((contDiffOn_matrix_inv_entry4 hUW_amb_open hg.smooth hdet_amb ρ ν).comp
              hx_Vq' hq_box_maps_amb)
      | inr ν =>
        dsimp only
        exact ContDiffOn.sum fun α _ =>
          ((hL_all_cd α).comp hx_Vq' hx_maps_Vq').mul
            ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ν α μ).comp
              hx_Vq' hq_box_maps_amb)
  obtain ⟨r_ode1, δ_ode1, hr_ode1_pos, hδ_ode1_pos, hδ_ode1_lt, hball_ode1, hfund1⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_y1_pos) hδ₁_pos hA_jac_cd
  let s_m1 : ℝ := -δ_ode1 / 2
  have hs_m1_mem : s_m1 ∈ Ioo (-δ_ode1) δ_ode1 :=
    ⟨by dsimp [s_m1]; linarith, by dsimp [s_m1]; linarith⟩
  have hs_m1_d1 : s_m1 ∈ Ioo (-δ₁) δ₁ :=
    ⟨by linarith [hs_m1_mem.1, hδ_ode1_lt], by linarith [hs_m1_mem.2, hδ_ode1_lt]⟩
  obtain ⟨Φ_jac, hΦ_jac_cd, hΦ_jac_init, hΦ_jac_ode⟩ :=
    hfund1 δ_ode1 s_m1 hδ_ode1_pos le_rfl hs_m1_mem
  have hf_sm1_lt0 : f (spacetimePoint4 0 (q_box (0, s_m1))) < f p₀ := by
    have h0_eq : f (spacetimePoint4 0 (q_box (0, 0))) = f p₀ := by
      have hmk0 : mkFlowZ 0 0 = 0 := by ext k; fin_cases k <;> rfl
      dsimp [q_box, p₀]; rw [hmk0, hΨ0]
    rw [← h0_eq]
    exact hf_strict_mono 0 (mem_ball_self hr_y1_pos) hs_m1_d1 ⟨by linarith, by linarith⟩
      (by dsimp [s_m1]; linarith)
  have hf_sm1_cont : ContinuousAt (fun y => f (spacetimePoint4 0 (q_box (y, s_m1)))) 0 := by
    have hpair_cont : ContinuousAt (fun y : Fin 2 → ℝ => (y, s_m1)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have h0_mem : ((0 : Fin 2 → ℝ), s_m1) ∈ ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ :=
      ⟨mem_ball_self hr_y1_pos, hs_m1_d1⟩
    have hqb_cont : ContinuousAt q_box (0, s_m1) :=
      hq_box_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds h0_mem)
    have hq0_Vf : q_box (0, s_m1) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' h0_mem)
    have hf0_cont : ContinuousAt (fun q => f (spacetimePoint4 0 q)) (q_box (0, s_m1)) :=
      (hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq0_Vf))).comp
        contDiff_spacetimePoint4_zero.continuous.continuousAt
    exact ContinuousAt.comp (g := fun q => f (spacetimePoint4 0 q))
      (f := fun y => q_box (y, s_m1)) hf0_cont
      (ContinuousAt.comp (g := q_box) (f := fun y => (y, s_m1)) hqb_cont hpair_cont)
  obtain ⟨r_sm1, hr_sm1_pos, hr_sm1_lt⟩ :=
    Metric.eventually_nhds_iff.mp (hf_sm1_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_sm1_lt0))
  let r_y_mid : ℝ := min r_y1 (min r_ode1 (r_sm1 / 2))
  have hr_y_mid_pos : 0 < r_y_mid := lt_min hr_y1_pos (lt_min hr_ode1_pos (half_pos hr_sm1_pos))
  have hr_y_mid_le_y1 : r_y_mid ≤ r_y1 := min_le_left _ _
  have hr_y_mid_le_ode1 : r_y_mid ≤ r_ode1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsm1_in_Wneg : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, q_box (y, s_m1) ∈ W_neg := by
    intro y hy
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_y1)
    have hy_sm1 : dist y 0 < r_sm1 :=
      lt_trans (lt_of_lt_of_le (mem_ball.mp hy) ((min_le_right _ _).trans (min_le_right _ _)))
        (half_lt_self hr_sm1_pos)
    have hq_Vf : q_box (y, s_m1) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hs_m1_d1⟩)
    exact hsub_neg (q_box (y, s_m1)) hq_Vf (hr_sm1_lt hy_sm1)
  let w_neg8 : Vec3 → (Fin 8 → ℝ) := fun q k =>
    let x := spacetimePoint4 0 q
    match e8.symm k with
    | Sum.inl μ => covectorLower4 g Z_neg x μ
    | Sum.inr μ => ∑ β : Fin 4, L_all x β * covDerivCovec4 g Z_neg x β μ
  have hZ_neg_time : ∀ q ∈ W_neg, ∀ t : ℝ,
      Z_neg (spacetimePoint4 t q) = Z_neg (spacetimePoint4 0 q) :=
    fun q hq t => vecField_spacetimePoint4_eq_of_commutes_stationary hW_neg
      (fun μ => (hZ_kill.smooth μ).of_le (by simp)) hZ_comm hq t
  have hZ_low_time : ∀ q ∈ W_neg, ∀ t : ℝ, ∀ μ : Fin 4,
      covectorLower4 g Z_neg (spacetimePoint4 t q) μ =
        covectorLower4 g Z_neg (spacetimePoint4 0 q) μ := by
    intro q hq t μ; unfold covectorLower4
    rw [hg_time q (hV_f_sub (hW_neg_sub hq)) t, hZ_neg_time q hq t]
  have hZ_low_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covectorLower4 g Z_neg x μ) (stationaryCylinder4 W_neg) := by
    intro μ; unfold covectorLower4
    exact ContDiffOn.sum fun ν _ =>
      ((hg.smooth μ ν).mono (stationaryCylinder4_mono (hW_neg_sub.trans hV_f_sub))).mul
        (hZ_kill.smooth ν)
  have hZ_cov_time : ∀ q ∈ W_neg, ∀ t : ℝ, ∀ β μ : Fin 4,
      covDerivCovec4 g Z_neg (spacetimePoint4 t q) β μ =
        covDerivCovec4 g Z_neg (spacetimePoint4 0 q) β μ := by
    intro q hq t β μ; unfold covDerivCovec4
    have hd : pderiv4 β (fun y => covectorLower4 g Z_neg y μ) (spacetimePoint4 t q) =
        pderiv4 β (fun y => covectorLower4 g Z_neg y μ) (spacetimePoint4 0 q) := by
      refine pderiv4_spacetimePoint4_eq_of_time_indep hW_neg ?_
        (fun r hr s => hZ_low_time r hr s μ) hq t β
      intro r hr
      exact (((hZ_low_cd μ).contDiffAt
        (hUW_neg_open.mem_nhds (by simpa [stationaryCylinder4] using hr))).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [hd]; congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hchris_time q (hV_f_sub (hW_neg_sub hq)) t σ β μ, hZ_low_time q hq t σ]
  have hZ_cov_cd : ∀ β μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivCovec4 g Z_neg x β μ)
        (stationaryCylinder4 W_neg) := by
    intro β μ; unfold covDerivCovec4
    refine (contDiffOn_pderiv4_top β hUW_neg_open (hZ_low_cd μ)).sub ?_
    exact ContDiffOn.sum fun σ _ =>
      ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ β μ).mono
        (stationaryCylinder4_mono (hW_neg_sub.trans hV_f_sub))).mul (hZ_low_cd σ)
  let w_sol8 : (Fin 2 → ℝ) × ℝ → (Fin 8 → ℝ) :=
    fun p i => ∑ k : Fin 8, w_neg8 (q_box (p.1, s_m1)) k * Φ_jac k p i
  have hw_sol8_cd : ∀ i : Fin 8,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => w_sol8 p i)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
    intro i
    refine ContDiffOn.sum fun k _ => ?_
    have hp_sm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1)) :=
      contDiff_fst.prodMk contDiff_const
    have hp_maps : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1)
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_mid_le_y1), hs_m1_d1⟩
    have hqb_sm1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box (p.1, s_m1)))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) :=
      contDiff_spacetimePoint4_zero.comp_contDiffOn (hq_box_cd.comp hp_sm1.contDiffOn hp_maps)
    have hqb_sm1_Wneg : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box (p.1, s_m1)))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_neg) :=
      fun p hp => by simpa [stationaryCylinder4] using hsm1_in_Wneg p.1 hp.1
    have hqb_sm1_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box (p.1, s_m1)))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 V_q') :=
      fun p hp => by simpa [stationaryCylinder4] using hq_box_maps_Vq' (hp_maps hp)
    have hw_k_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => w_neg8 (q_box (p.1, s_m1)) k)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
      dsimp only [w_neg8]
      cases e8.symm k with
      | inl μ => dsimp only; exact (hZ_low_cd μ).comp hqb_sm1_cd hqb_sm1_Wneg
      | inr μ =>
        dsimp only
        exact ContDiffOn.sum fun β _ =>
          ((hL_all_cd β).comp hqb_sm1_cd hqb_sm1_Vq').mul
            ((hZ_cov_cd β μ).comp hqb_sm1_cd hqb_sm1_Wneg)
    have hsub_box : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_ode1 ×ˢ Ioo (-δ_ode1) δ_ode1 :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_mid_le_ode1), hp.2⟩
    exact hw_k_cd.mul ((hΦ_jac_cd k i).mono hsub_box)
  have hw_sol8_init : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid,
      w_sol8 (y, s_m1) = w_neg8 (q_box (y, s_m1)) := by
    intro y hy
    have hy_ode : y ∈ ball (0 : Fin 2 → ℝ) r_ode1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1)
    ext i; dsimp [w_sol8]; simp_rw [hΦ_jac_init _ y hy_ode]; simp [basisVecFin]
  have hw_sol8_ode : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, ∀ s ∈ Ioo (-δ_ode1) δ_ode1,
      ∀ i : Fin 8,
        HasDerivAt (fun τ => w_sol8 (y, τ) i)
          (∑ j : Fin 8, A_jac (y, s) i j * w_sol8 (y, s) j) s := by
    intro y hy s hs i
    have hy_ode : y ∈ ball (0 : Fin 2 → ℝ) r_ode1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1)
    have hd : HasDerivAt (fun τ => ∑ k : Fin 8, w_neg8 (q_box (y, s_m1)) k * Φ_jac k (y, τ) i)
        (∑ k : Fin 8, w_neg8 (q_box (y, s_m1)) k *
          (∑ j : Fin 8, A_jac (y, s) i j * Φ_jac k (y, s) j)) s :=
      HasDerivAt.fun_sum fun k _ => (hΦ_jac_ode k y hy_ode s hs i).const_mul _
    have hrhs : (∑ k : Fin 8, w_neg8 (q_box (y, s_m1)) k *
          (∑ j : Fin 8, A_jac (y, s) i j * Φ_jac k (y, s) j)) =
        ∑ j : Fin 8, A_jac (y, s) i j * w_sol8 (y, s) j := by
      dsimp [w_sol8]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rwa [hrhs] at hd
  let pairG : Vec3 → (Fin 2 → ℝ) × ℝ := fun q => (projFlowY (G q), G q 2)
  have hpairG_cd : ContDiffOn ℝ (⊤ : ℕ∞) pairG V_q' :=
    (contDiff_projFlowY.comp_contDiffOn hG_cd).prodMk ((coordCLM3 2).contDiff.comp_contDiffOn hG_cd)
  let W_loc1 : Set Vec3 :=
    {q ∈ V_q' | pairG q ∈ ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1}
  have hW_loc1_open : IsOpen W_loc1 :=
    hpairG_cd.continuousOn.isOpen_inter_preimage hV_q' (isOpen_ball.prod isOpen_Ioo)
  have hW_loc1_sub_Vq' : W_loc1 ⊆ V_q' := fun _ hq => hq.1
  have hq0_Wloc1 : q₀ ∈ W_loc1 := by
    refine ⟨hq0_Vq', ?_⟩
    dsimp [pairG]; rw [hGq0]
    have hpy0 : projFlowY 0 = 0 := by ext j; fin_cases j <;> rfl
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hpy0, hz20]
    exact ⟨mem_ball_self hr_y_mid_pos, ⟨by linarith, by linarith⟩⟩
  have hq_box_in_Wloc1 : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, ∀ s ∈ Ioo (-δ_ode1) δ_ode1,
      q_box (y, s) ∈ W_loc1 ∧ pairG (q_box (y, s)) = (y, s) := by
    intro y hy s hs
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_y1)
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hδ_ode1_lt]⟩
    obtain ⟨hq_Vq', hG_eq⟩ := hΨG_box y hy_y1 s hs_d1
    have hpair : pairG (q_box (y, s)) = (y, s) := by
      dsimp [pairG, q_box]; rw [hG_eq, projFlowY_mkFlowZ y s]; rfl
    exact ⟨⟨hq_Vq', by rw [hpair]; exact ⟨hy, hs⟩⟩, hpair⟩
  let Ξ1 : VecField4 := fun x μ => w_sol8 (pairG (spatialProj4 x)) (e8 (Sum.inl μ))
  let H_eta1 : VecField4 := fun x μ => w_sol8 (pairG (spatialProj4 x)) (e8 (Sum.inr μ))
  let Z_ext1 : VecField4 := fun x ρ => ∑ ν : Fin 4, (g x)⁻¹ ρ ν * Ξ1 x ν
  have hΞ1_time : ∀ q : Vec3, ∀ t : ℝ, Ξ1 (spacetimePoint4 t q) = Ξ1 (spacetimePoint4 0 q) :=
    fun _ _ => rfl
  have hH_eta1_time : ∀ q : Vec3, ∀ t : ℝ,
      H_eta1 (spacetimePoint4 t q) = H_eta1 (spacetimePoint4 0 q) := fun _ _ => rfl
  have hZ_ext1_time : ∀ q ∈ W_loc1, ∀ t : ℝ,
      Z_ext1 (spacetimePoint4 t q) = Z_ext1 (spacetimePoint4 0 q) := by
    intro q hq t; ext ρ; dsimp [Z_ext1]
    rw [hginv_time q (hV_f_sub (hVq'_sub_Vf hq.1)) t]; rfl
  have hΞ1_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Ξ1 x μ) (stationaryCylinder4 W_loc1) := by
    intro μ
    have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => pairG (spatialProj4 x))
        (stationaryCylinder4 W_loc1) :=
      (hpairG_cd.mono hW_loc1_sub_Vq').comp contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
    exact (hw_sol8_cd (e8 (Sum.inl μ))).comp hp_cd (fun _ hx => hx.2)
  have hH_eta1_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H_eta1 x μ) (stationaryCylinder4 W_loc1) := by
    intro μ
    have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => pairG (spatialProj4 x))
        (stationaryCylinder4 W_loc1) :=
      (hpairG_cd.mono hW_loc1_sub_Vq').comp contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
    exact (hw_sol8_cd (e8 (Sum.inr μ))).comp hp_cd (fun _ hx => hx.2)
  have hZ_ext1_cd : ∀ ρ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext1 x ρ) (stationaryCylinder4 W_loc1) := by
    intro ρ
    have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
      stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
    exact ContDiffOn.sum fun ν _ =>
      ((contDiffOn_matrix_inv_entry4 hUW_amb_open hg.smooth hdet_amb ρ ν).mono hsub_amb).mul
        (hΞ1_cd ν)
  have hcovLower_Z_ext1 : ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      covectorLower4 g Z_ext1 x μ = Ξ1 x μ := by
    intro x hx μ
    have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hdet_amb x (hV_f_sub (hVq'_sub_Vf hx.1)))
    have hmul := Matrix.mul_nonsing_inv (g x) hu
    unfold covectorLower4; dsimp [Z_ext1]
    calc
      ∑ ρ : Fin 4, g x μ ρ * (∑ ν : Fin 4, (g x)⁻¹ ρ ν * Ξ1 x ν)
        = ∑ ν : Fin 4, (∑ ρ : Fin 4, g x μ ρ * (g x)⁻¹ ρ ν) * Ξ1 x ν := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => by ring
      _ = ∑ ν : Fin 4, ((g x * (g x)⁻¹) μ ν) * Ξ1 x ν :=
            Finset.sum_congr rfl fun ν _ => by rw [Matrix.mul_apply]
      _ = Ξ1 x μ := by rw [hmul]; simp [Matrix.one_apply]
  have hUW_loc1_open : IsOpen (stationaryCylinder4 W_loc1) := isOpen_stationaryCylinder4 hW_loc1_open
  have hH_eta1_eq : ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      H_eta1 x μ = ∑ β : Fin 4, L_all x β * covDerivCovec4 g Z_ext1 x β μ := by
    intro x hx μ
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs : s ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_y1)
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hδ_ode1_lt]⟩
    have hγ_d := hΨ_s_deriv y hy_y1 s hs_d1
    have hev_curve : (fun τ => Ξ1 (spacetimePoint4 0 (q_box (y, τ))) μ) =ᶠ[nhds s]
        (fun τ => w_sol8 (y, τ) (e8 (Sum.inl μ))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      dsimp [Ξ1]; rw [spatialProj4_spacetimePoint4, (hq_box_in_Wloc1 y hy τ hτ).2]
    have hΞ_s_deriv := (hw_sol8_ode y hy s hs (e8 (Sum.inl μ))).congr_of_eventuallyEq hev_curve
    have hx_eq : x = spacetimePoint4 (x 0) (q_box (y, s)) := by
      rw [hqb_ys]; exact (spacetimePoint4_eta x).symm
    have hΞ_diff : DifferentiableAt ℝ (fun z => Ξ1 z μ)
        (spacetimePoint4 (x 0) (q_box (y, s))) := by
      rw [← hx_eq]
      exact (((hΞ1_cd μ).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hchain := hasDerivAt_fiber_of_time_indep hW_loc1_open
      (fun r _ τ => congr_fun (hΞ1_time r τ) μ)
      (by dsimp [q_box] at hqb_ys; rw [hqb_ys]; exact hq_W1) hγ_d (x 0) hΞ_diff
    have heq_d := hchain.unique hΞ_s_deriv
    have hrhs_exp :
        (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inl μ)) j * w_sol8 (y, s) j) =
          (∑ ν : Fin 4, (∑ β : Fin 4, L_all (spacetimePoint4 0 q) β *
              christoffel4 g (spacetimePoint4 0 q) ν β μ) * Ξ1 x ν) +
          H_eta1 x μ := by
      rw [← e8.sum_comp, Fintype.sum_sum_type]
      have hpair_x : pairG (spatialProj4 x) = (y, s) := rfl
      have h1 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inl ν)) *
          w_sol8 (y, s) (e8 (Sum.inl ν))) =
          ∑ ν : Fin 4, (∑ β : Fin 4, L_all (spacetimePoint4 0 q) β *
              christoffel4 g (spacetimePoint4 0 q) ν β μ) * Ξ1 x ν := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        dsimp [A_jac, Ξ1]
        rw [e8.symm_apply_apply, e8.symm_apply_apply, hqb_ys, hpair_x]
      have h2 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
          w_sol8 (y, s) (e8 (Sum.inr ν))) = H_eta1 x μ := by
        have hs2 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
            w_sol8 (y, s) (e8 (Sum.inr ν)) =
            (if ν = μ then 1 else 0) * w_sol8 (y, s) (e8 (Sum.inr ν)) := by
          intro ν; dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
        simp_rw [hs2]; simp [H_eta1, hpair_x]
      rw [h1, h2]
    have hΨ_ys : Ψ (mkFlowZ y s) = q := hqb_ys
    have hx_eq' : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    rw [hΨ_ys, ← hx_eq', hrhs_exp] at heq_d
    have hlow_ev : (fun z => covectorLower4 g Z_ext1 z μ) =ᶠ[nhds x] (fun z => Ξ1 z μ) := by
      filter_upwards [hUW_loc1_open.mem_nhds hx] with z hz
      exact hcovLower_Z_ext1 z hz μ
    have hd_low : ∀ β : Fin 4,
        pderiv4 β (fun z => covectorLower4 g Z_ext1 z μ) x = pderiv4 β (fun z => Ξ1 z μ) x :=
      fun β => pderiv4_eq_of_eventuallyEq hlow_ev β
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_W1.1)
    have hLx : L_all (spacetimePoint4 0 q) = L_all x := by
      conv_rhs => rw [hxt, hL_all_time q (x 0)]
    have hcx : ∀ ν β : Fin 4, christoffel4 g (spacetimePoint4 0 q) ν β μ = christoffel4 g x ν β μ := by
      intro ν β; conv_rhs => rw [hxt, hchris_time q hq_amb (x 0)]
    simp_rw [hLx, hcx] at heq_d
    unfold covDerivCovec4
    simp_rw [hd_low, hcovLower_Z_ext1 x hx]
    simp only [Fin.sum_univ_four] at heq_d ⊢
    linarith
  have hZ_ext1_jacobi : ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L_all x α * L_all x β * covDeriv2Covec4 g Z_ext1 x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 x ρ := by
    intro x hx μ
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs : s ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_y1)
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hδ_ode1_lt]⟩
    have hγ_d := hΨ_s_deriv y hy_y1 s hs_d1
    have hev_curve : (fun τ => H_eta1 (spacetimePoint4 0 (q_box (y, τ))) μ) =ᶠ[nhds s]
        (fun τ => w_sol8 (y, τ) (e8 (Sum.inr μ))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      dsimp [H_eta1]; rw [spatialProj4_spacetimePoint4, (hq_box_in_Wloc1 y hy τ hτ).2]
    have hH_s_deriv := (hw_sol8_ode y hy s hs (e8 (Sum.inr μ))).congr_of_eventuallyEq hev_curve
    have hx_eq : x = spacetimePoint4 (x 0) (q_box (y, s)) := by
      rw [hqb_ys]; exact (spacetimePoint4_eta x).symm
    have hH_diff : DifferentiableAt ℝ (fun z => H_eta1 z μ)
        (spacetimePoint4 (x 0) (q_box (y, s))) := by
      rw [← hx_eq]
      exact (((hH_eta1_cd μ).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hchain := hasDerivAt_fiber_of_time_indep hW_loc1_open
      (fun r _ τ => congr_fun (hH_eta1_time r τ) μ)
      (by dsimp [q_box] at hqb_ys; rw [hqb_ys]; exact hq_W1) hγ_d (x 0) hH_diff
    have heq_d := hchain.unique hH_s_deriv
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_W1.1)
    have hLx : L_all (spacetimePoint4 0 q) = L_all x := by
      conv_rhs => rw [hxt, hL_all_time q (x 0)]
    have hcx : ∀ ν α : Fin 4, christoffel4 g (spacetimePoint4 0 q) ν α μ = christoffel4 g x ν α μ := by
      intro ν α; conv_rhs => rw [hxt, hchris_time q hq_amb (x 0)]
    have hrx : ∀ α β ρ : Fin 4,
        riemannLow4 g (spacetimePoint4 0 q) μ β α ρ = riemannLow4 g x μ β α ρ := by
      intro α β ρ; conv_rhs => rw [hxt, hriem_time q hq_amb (x 0)]
    have hgix : ∀ ρ ν : Fin 4, (g (spacetimePoint4 0 q))⁻¹ ρ ν = (g x)⁻¹ ρ ν := by
      intro ρ ν; conv_rhs => rw [hxt, hginv_time q hq_amb (x 0)]
    have hrhs_exp :
        (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inr μ)) j * w_sol8 (y, s) j) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 x ρ) +
          (∑ ν : Fin 4, (∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ) * H_eta1 x ν) := by
      rw [← e8.sum_comp, Fintype.sum_sum_type]
      have hpair_x : pairG (spatialProj4 x) = (y, s) := rfl
      have h1 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inl ν)) *
          w_sol8 (y, s) (e8 (Sum.inl ν))) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 x ρ := by
        have hs1 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inl ν)) *
            w_sol8 (y, s) (e8 (Sum.inl ν)) =
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν) * Ξ1 x ν := by
          intro ν; dsimp [A_jac, Ξ1]
          rw [e8.symm_apply_apply, e8.symm_apply_apply, hqb_ys, hpair_x]
          simp_rw [hLx, hrx, hgix]
        simp_rw [hs1]; dsimp [Z_ext1]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => by ring
      have h2 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inr ν)) *
          w_sol8 (y, s) (e8 (Sum.inr ν))) =
          ∑ ν : Fin 4, (∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ) * H_eta1 x ν := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        dsimp [A_jac, H_eta1]
        rw [e8.symm_apply_apply, e8.symm_apply_apply, hqb_ys, hpair_x]
        simp_rw [hLx, hcx]
      rw [h1, h2]
    have hΨ_ys : Ψ (mkFlowZ y s) = q := hqb_ys
    have hx_eq' : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    rw [hΨ_ys, ← hx_eq', hrhs_exp] at heq_d
    have hZ1_cov_cd : ∀ β ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivCovec4 g Z_ext1 z β ν)
          (stationaryCylinder4 W_loc1) := by
      intro β ν; unfold covDerivCovec4
      have hlow_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g Z_ext1 z ν)
          (stationaryCylinder4 W_loc1) := (hΞ1_cd ν).congr fun z hz => hcovLower_Z_ext1 z hz ν
      refine (contDiffOn_pderiv4_top β hUW_loc1_open hlow_cd).sub ?_
      have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
        stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
      exact ContDiffOn.sum fun σ _ =>
        ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ β ν).mono hsub_amb).mul
          ((hΞ1_cd σ).congr fun z hz => hcovLower_Z_ext1 z hz σ)
    have hL_diff_x : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => L_all z β) x := fun β =>
      (((hL_all_cd β).contDiffAt
        ((isOpen_stationaryCylinder4 hV_q').mem_nhds hx.1)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hF_diff_x : ∀ β : Fin 4,
        DifferentiableAt ℝ (fun z => covDerivCovec4 g Z_ext1 z β μ) x := fun β =>
      (((hZ1_cov_cd β μ).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hH_ev : (fun z => H_eta1 z μ) =ᶠ[nhds x]
        (fun z => ∑ β : Fin 4, L_all z β * covDerivCovec4 g Z_ext1 z β μ) := by
      filter_upwards [hUW_loc1_open.mem_nhds hx] with z hz
      exact hH_eta1_eq z hz μ
    have hdH : ∀ α : Fin 4,
        pderiv4 α (fun z => H_eta1 z μ) x =
          ∑ β : Fin 4, (pderiv4 α (fun z => L_all z β) x * covDerivCovec4 g Z_ext1 x β μ +
            L_all x β * pderiv4 α (fun z => covDerivCovec4 g Z_ext1 z β μ) x) := by
      intro α
      rw [pderiv4_eq_of_eventuallyEq hH_ev α,
          pderiv4_sum univ (fun β _ => (hL_diff_x β).fun_mul (hF_diff_x β)) α]
      exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_diff_x β) (hF_diff_x β) α
    have hgeod_x : ∀ τ : Fin 4,
        (∑ α : Fin 4, L_all x α * pderiv4 α (fun z => L_all z τ) x) =
          -∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g x τ α β * L_all x α * L_all x β := by
      intro τ
      have h0 := congr_fun (hL_all_geod x hx.1) τ
      unfold covDerivVec4 covDerivAlongVec4 at h0
      simp only [Pi.zero_apply] at h0; linarith
    simp_rw [hdH, hH_eta1_eq x hx] at heq_d
    unfold covDeriv2Covec4
    have hcomb := geod_second_covDeriv_comb4 (L_all x)
      (fun α β => pderiv4 α (fun z => L_all z β) x)
      (christoffel4 g x) (covDerivCovec4 g Z_ext1 x)
      (fun α β => pderiv4 α (fun y => covDerivCovec4 g Z_ext1 y β μ) x) μ hgeod_x
    rw [hLx] at heq_d
    linarith
  have hZ_ext1_agree : ∀ x ∈ stationaryCylinder4 W_loc1,
      f x < f p₀ → Z_ext1 x = Z_neg x := by
    intro x hx hfx_lt
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_y1)
    have hf0_q_lt : f (spacetimePoint4 0 (q_box (y, s₁))) < f p₀ := by
      rw [hqb_ys1]
      have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
      rw [← hf_time q (hVq'_sub_Vf hq_W1.1) (x 0), ← hxt]; exact hfx_lt
    have hf0_sm1_lt : f (spacetimePoint4 0 (q_box (y, s_m1))) < f p₀ := by
      have hy_sm1 : dist y 0 < r_sm1 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) ((min_le_right _ _).trans (min_le_right _ _)))
          (half_lt_self hr_sm1_pos)
      exact hr_sm1_lt hy_sm1
    let s_top : ℝ := max s_m1 s₁
    have hs_top_mem : s_top ∈ Ioo (-δ_ode1) δ_ode1 :=
      ⟨lt_of_lt_of_le hs_m1_mem.1 (le_max_left _ _), max_lt hs_m1_mem.2 hs₁.2⟩
    have hf_stop_lt : f (spacetimePoint4 0 (q_box (y, s_top))) < f p₀ := by
      rcases max_choice s_m1 s₁ with htop | htop <;> rw [show s_top = _ from htop]
      · exact hf0_sm1_lt
      · exact hf0_q_lt
    have hstop_d1 : s_top ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs_top_mem.1, hδ_ode1_lt], by linarith [hs_top_mem.2, hδ_ode1_lt]⟩
    have hf_curve_cont : ContinuousAt (fun τ => f (spacetimePoint4 0 (q_box (y, τ)))) s_top := by
      have hp_cont : ContinuousAt (fun τ : ℝ => (y, τ)) s_top :=
        continuousAt_const.prodMk continuousAt_id
      have hqb_c : ContinuousAt q_box (y, s_top) :=
        hq_box_cd.continuousOn.continuousAt
          ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy_y1, hstop_d1⟩)
      have hq_Vf : q_box (y, s_top) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hstop_d1⟩)
      have hf0_c : ContinuousAt (fun r => f (spacetimePoint4 0 r)) (q_box (y, s_top)) :=
        (hf_cd.continuousOn.continuousAt
          (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).comp
          contDiff_spacetimePoint4_zero.continuous.continuousAt
      exact (hf0_c.comp hqb_c).comp hp_cont
    obtain ⟨r_t, hr_t_pos, hr_t_lt⟩ :=
      Metric.eventually_nhds_iff.mp (hf_curve_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_stop_lt))
    let s_hi : ℝ := s_top + min (r_t / 2) ((δ_ode1 - s_top) / 2)
    have hs_hi_gt : s_top < s_hi := by
      have : 0 < min (r_t / 2) ((δ_ode1 - s_top) / 2) :=
        lt_min (half_pos hr_t_pos) (by linarith [hs_top_mem.2])
      dsimp [s_hi]; linarith
    have hs_hi_lt : s_hi < δ_ode1 := by
      have : min (r_t / 2) ((δ_ode1 - s_top) / 2) ≤ (δ_ode1 - s_top) / 2 := min_le_right _ _
      dsimp [s_hi]; linarith [hs_top_mem.2]
    have hf_shi_lt : f (spacetimePoint4 0 (q_box (y, s_hi))) < f p₀ := by
      apply hr_t_lt
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_hi_gt)]
      have : s_hi - s_top ≤ r_t / 2 := by
        dsimp [s_hi]; linarith [min_le_left (r_t / 2) ((δ_ode1 - s_top) / 2)]
      linarith
    have hsub_Wneg : ∀ s ∈ Ioo (-δ_ode1) s_hi, q_box (y, s) ∈ W_neg := by
      intro s hs
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩
      have hshi_d1 : s_hi ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hs.2, hδ_ode1_lt], by linarith [hs_hi_lt, hδ_ode1_lt]⟩
      have hlt_shi : f (spacetimePoint4 0 (q_box (y, s))) <
          f (spacetimePoint4 0 (q_box (y, s_hi))) :=
        hf_strict_mono y hy_y1 hs_d1 hshi_d1 hs.2
      exact hsub_neg (q_box (y, s)) (hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩))
        (lt_trans hlt_shi hf_shi_lt)
    have hu_neg_ode : ∀ s ∈ Ioo (-δ_ode1) s_hi, ∀ i : Fin 8,
        HasDerivAt (fun τ => w_neg8 (q_box (y, τ)) i)
          (∑ j : Fin 8, A_jac (y, s) i j * w_neg8 (q_box (y, s)) j) s := by
      intro s hs i
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩
      have hq_Wneg : q_box (y, s) ∈ W_neg := hsub_Wneg s hs
      have hq_Vq' : q_box (y, s) ∈ V_q' := hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩
      let xs := spacetimePoint4 0 (q_box (y, s))
      have hxs_Wneg : xs ∈ stationaryCylinder4 W_neg := by simpa [xs, stationaryCylinder4] using hq_Wneg
      have hxs_amb : xs ∈ stationaryCylinder4 W_amb := hV_f_sub (hW_neg_sub hq_Wneg)
      have hγ_d := hΨ_s_deriv y hy_y1 s hs_d1
      rw [← e8.apply_symm_apply i]
      cases e8.symm i with
      | inl μ =>
        have hfn : (fun τ => w_neg8 (q_box (y, τ)) (e8 (Sum.inl μ))) =
            fun τ => covectorLower4 g Z_neg (spacetimePoint4 0 (q_box (y, τ))) μ := by
          ext τ; dsimp [w_neg8]; rw [e8.symm_apply_apply]
        rw [hfn]
        have hdiff : DifferentiableAt ℝ (fun z => covectorLower4 g Z_neg z μ) xs :=
          (((hZ_low_cd μ).contDiffAt (hUW_neg_open.mem_nhds hxs_Wneg)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hchain := hasDerivAt_fiber_of_time_indep hW_neg
          (fun r hr τ => hZ_low_time r hr τ μ) hq_Wneg hγ_d 0 hdiff
        have hrhs : (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inl μ)) j * w_neg8 (q_box (y, s)) j) =
            ∑ α : Fin 4, L_all xs α * pderiv4 α (fun z => covectorLower4 g Z_neg z μ) xs := by
          rw [← e8.sum_comp, Fintype.sum_sum_type]
          have h1 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inl ν)) *
              w_neg8 (q_box (y, s)) (e8 (Sum.inl ν))) =
              ∑ ν : Fin 4, (∑ β : Fin 4, L_all xs β * christoffel4 g xs ν β μ) *
                covectorLower4 g Z_neg xs ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            dsimp [A_jac, w_neg8, xs]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
          have h2 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
              w_neg8 (q_box (y, s)) (e8 (Sum.inr ν))) =
              ∑ β : Fin 4, L_all xs β * covDerivCovec4 g Z_neg xs β μ := by
            have hs2 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
                w_neg8 (q_box (y, s)) (e8 (Sum.inr ν)) =
                (if ν = μ then 1 else 0) * w_neg8 (q_box (y, s)) (e8 (Sum.inr ν)) := by
              intro ν; dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
            simp_rw [hs2]; simp [w_neg8, xs]
          rw [h1, h2]; unfold covDerivCovec4; simp only [Fin.sum_univ_four]; ring
        rwa [hrhs]
      | inr μ =>
        have hfn : (fun τ => w_neg8 (q_box (y, τ)) (e8 (Sum.inr μ))) =
            fun τ => ∑ β : Fin 4,
              L_all (spacetimePoint4 0 (q_box (y, τ))) β *
                covDerivCovec4 g Z_neg (spacetimePoint4 0 (q_box (y, τ))) β μ := by
          ext τ; dsimp [w_neg8]; rw [e8.symm_apply_apply]
        rw [hfn]
        let η_neg : Vec4 → ℝ := fun z => ∑ β : Fin 4, L_all z β * covDerivCovec4 g Z_neg z β μ
        have hW_int_open : IsOpen (V_q' ∩ W_neg) := hV_q'.inter hW_neg
        have hq_int : q_box (y, s) ∈ V_q' ∩ W_neg := ⟨hq_Vq', hq_Wneg⟩
        have hη_time : ∀ r ∈ V_q' ∩ W_neg, ∀ τ : ℝ,
            η_neg (spacetimePoint4 τ r) = η_neg (spacetimePoint4 0 r) := by
          intro r hr τ; dsimp [η_neg]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hL_all_time r τ, hZ_cov_time r hr.2 τ β μ]
        have hL_diff_xs : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => L_all z β) xs := fun β =>
          (((hL_all_cd β).contDiffAt
            ((isOpen_stationaryCylinder4 hV_q').mem_nhds
              (by simpa [xs, stationaryCylinder4] using hq_Vq'))).of_le
            (by simp)).differentiableAt one_ne_zero
        have hF_diff_xs : ∀ β : Fin 4,
            DifferentiableAt ℝ (fun z => covDerivCovec4 g Z_neg z β μ) xs := fun β =>
          (((hZ_cov_cd β μ).contDiffAt (hUW_neg_open.mem_nhds hxs_Wneg)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hη_diff : DifferentiableAt ℝ η_neg xs :=
          DifferentiableAt.fun_sum fun β _ => (hL_diff_xs β).mul (hF_diff_xs β)
        have hchain := hasDerivAt_fiber_of_time_indep hW_int_open hη_time hq_int hγ_d 0 hη_diff
        have hdη : ∀ α : Fin 4,
            pderiv4 α η_neg xs =
              ∑ β : Fin 4, (pderiv4 α (fun z => L_all z β) xs * covDerivCovec4 g Z_neg xs β μ +
                L_all xs β * pderiv4 α (fun z => covDerivCovec4 g Z_neg z β μ) xs) := by
          intro α; dsimp [η_neg]
          rw [pderiv4_sum univ (fun β _ => (hL_diff_xs β).fun_mul (hF_diff_xs β)) α]
          exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_diff_xs β) (hF_diff_xs β) α
        have hgeod_xs : ∀ τ : Fin 4,
            (∑ α : Fin 4, L_all xs α * pderiv4 α (fun z => L_all z τ) xs) =
              -∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g xs τ α β * L_all xs α * L_all xs β := by
          intro τ
          have h0 := congr_fun (hL_all_geod xs (by simpa [xs, stationaryCylinder4] using hq_Vq')) τ
          unfold covDerivVec4 covDerivAlongVec4 at h0
          simp only [Pi.zero_apply] at h0; linarith
        have hg_neg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_neg) :=
          { open_domain := hUW_neg_open
            smooth := fun a b => (hg.smooth a b).mono
              (stationaryCylinder4_mono (hW_neg_sub.trans hV_f_sub))
            lorentzian := fun z hz => hg.lorentzian z (hV_f_sub (hW_neg_sub hz)) }
        have hkost : ∀ α β : Fin 4,
            pderiv4 α (fun z => covDerivCovec4 g Z_neg z β μ) xs -
              ∑ τ : Fin 4, (christoffel4 g xs τ α β * covDerivCovec4 g Z_neg xs τ μ +
                christoffel4 g xs τ α μ * covDerivCovec4 g Z_neg xs β τ) =
              ∑ ρ : Fin 4, riemannLow4 g xs μ β α ρ * Z_neg xs ρ :=
          fun α β => kostant_killing_second_covDeriv4 hg_neg hZ_kill hxs_Wneg α β μ
        have hZ_raise : ∀ ρ : Fin 4,
            Z_neg xs ρ = ∑ ν : Fin 4, (g xs)⁻¹ ρ ν * covectorLower4 g Z_neg xs ν :=
          fun ρ => (raise_covectorLower4_eq (hdet_amb xs hxs_amb) ρ).symm
        have hrhs : (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inr μ)) j * w_neg8 (q_box (y, s)) j) =
            ∑ α : Fin 4, L_all xs α * pderiv4 α η_neg xs := by
          rw [← e8.sum_comp, Fintype.sum_sum_type]
          have h1 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inl ν)) *
              w_neg8 (q_box (y, s)) (e8 (Sum.inl ν))) =
              ∑ α : Fin 4, ∑ β : Fin 4, L_all xs α * L_all xs β *
                (∑ ρ : Fin 4, riemannLow4 g xs μ β α ρ * Z_neg xs ρ) := by
            have hs1 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inl ν)) *
                w_neg8 (q_box (y, s)) (e8 (Sum.inl ν)) =
                (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                  L_all xs α * L_all xs β * riemannLow4 g xs μ β α ρ * (g xs)⁻¹ ρ ν) *
                  covectorLower4 g Z_neg xs ν := by
              intro ν; dsimp [A_jac, w_neg8, xs]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
            simp_rw [hs1, hZ_raise, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => by ring
          have h2 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inr ν)) *
              w_neg8 (q_box (y, s)) (e8 (Sum.inr ν))) =
              ∑ ν : Fin 4, (∑ α : Fin 4, L_all xs α * christoffel4 g xs ν α μ) *
                (∑ β : Fin 4, L_all xs β * covDerivCovec4 g Z_neg xs β ν) := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            dsimp [A_jac, w_neg8, xs]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
          rw [h1, h2]; simp_rw [← hkost, hdη]
          have hcomb_xs := geod_second_covDeriv_comb4 (L_all xs)
            (fun α β => pderiv4 α (fun z => L_all z β) xs)
            (christoffel4 g xs) (covDerivCovec4 g Z_neg xs)
            (fun α β => pderiv4 α (fun z => covDerivCovec4 g Z_neg z β μ) xs) μ hgeod_xs
          linarith
        rwa [hrhs]
    have hsm1_in_sub : s_m1 ∈ Ioo (-δ_ode1) s_hi :=
      ⟨hs_m1_mem.1, lt_of_le_of_lt (le_max_left _ _) hs_hi_gt⟩
    have hs1_in_sub : s₁ ∈ Ioo (-δ_ode1) s_hi :=
      ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
    have hA_cont : ∀ i j : Fin 8, ContinuousOn (fun s => A_jac (y, s) i j) (Ioo (-δ_ode1) s_hi) := by
      intro i j
      have hp_c : ContinuousOn (fun s : ℝ => (y, s)) (Ioo (-δ_ode1) s_hi) :=
        continuousOn_const.prodMk continuousOn_id
      exact (hA_jac_cd i j).continuousOn.comp hp_c fun s hs =>
        ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩⟩
    have heq_w := linear_ode_fin_unique_on_Ioo hsm1_in_sub hA_cont
      (hw_sol8_init y hy)
      (fun s hs i => hw_sol8_ode y hy s ⟨hs.1, lt_trans hs.2 hs_hi_lt⟩ i)
      hu_neg_ode s₁ hs1_in_sub
    have hΞ_eq : ∀ ν : Fin 4, Ξ1 x ν = covectorLower4 g Z_neg (spacetimePoint4 0 q) ν := by
      intro ν
      have h1 := congr_fun heq_w (e8 (Sum.inl ν))
      change w_sol8 (y, s₁) (e8 (Sum.inl ν)) = _
      rw [h1, hqb_ys1]; dsimp [w_neg8]; rw [e8.symm_apply_apply]
    have hq_Wneg1 : q ∈ W_neg := by rw [← hqb_ys1]; exact hsub_Wneg s₁ hs1_in_sub
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    ext ρ; dsimp [Z_ext1]; simp_rw [hΞ_eq]
    rw [hxt, hginv_time q (hV_f_sub (hW_neg_sub hq_Wneg1)) (x 0), hZ_neg_time q hq_Wneg1 (x 0)]
    exact raise_covectorLower4_eq
      (hdet_amb _ (by simpa [stationaryCylinder4] using hV_f_sub (hW_neg_sub hq_Wneg1))) ρ
  exact ⟨r_y_mid, δ_ode1, W_loc1, Z_ext1, hr_y_mid_pos, hr_y_mid_le_y1, hδ_ode1_pos, hδ_ode1_lt,
    rfl, hW_loc1_open, hq0_Wloc1, hW_loc1_sub_Vq', hZ_ext1_cd, hZ_ext1_time,
    hZ_ext1_agree, hZ_ext1_jacobi⟩

/-- Step 2A-3: Solve the `m = 17` inhomogeneous linear transport system along `L_all` for the
skew-symmetric auxiliary 2-form `ω_skew` (`IK 2013` eq. `(2.9)`) with `ω_skew = 0` on
`{f < f(0, q₀)}`. -/
private lemma exists_auxiliary_skew_twoForm_on_flowbox
    {W_amb V_f W_neg V_q' W_loc1 : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hV_q' : IsOpen V_q') (hW_loc1_open : IsOpen W_loc1)
    (hV_f_sub : V_f ⊆ W_amb) (_hW_neg_sub : W_neg ⊆ V_f)
    (hVq'_sub_Vf : V_q' ⊆ V_f) (hW_loc1_sub_Vq' : W_loc1 ⊆ V_q')
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq0_Vq' : q₀ ∈ V_q')
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    {Ψ G : Vec3 → Vec3} {L_all Z_ext1 : VecField4} {r_y1 δ₁ r_y_mid δ_ode1 : ℝ}
    (hr_y1_pos : 0 < r_y1) (hr_y_mid_pos : 0 < r_y_mid) (hr_y_mid_le_y1 : r_y_mid ≤ r_y1)
    (hδ_ode1_pos : 0 < δ_ode1) (hδ_ode1_lt : δ_ode1 < δ₁)
    (hW_loc1_def : W_loc1 = {q ∈ V_q' | (projFlowY (G q), G q 2) ∈
      ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1})
    (hΨ0 : Ψ 0 = q₀) (hGq0 : G q₀ = 0)
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G V_q')
    (hq_box_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁))
    (hΨG_box : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      Ψ (mkFlowZ y s) ∈ V_q' ∧ G (Ψ (mkFlowZ y s)) = mkFlowZ y s)
    (hΨG : ∀ q ∈ V_q', Ψ (G q) = q)
    (hL_all_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q'))
    (hL_all_time : ∀ q : Vec3, ∀ t : ℝ, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q))
    (hΨ_s_deriv : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      ∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
        (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s)
    (hf_strict_mono : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
      StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁))
    (hZ_ext1_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext1 x μ) (stationaryCylinder4 W_loc1))
    (hZ_ext1_time : ∀ q ∈ W_loc1, ∀ t : ℝ, Z_ext1 (spacetimePoint4 t q) = Z_ext1 (spacetimePoint4 0 q))
    (hZ_ext1_agree : ∀ x ∈ stationaryCylinder4 W_loc1,
      f x < f (spacetimePoint4 0 q₀) → Z_ext1 x = Z_neg x) :
    ∃ (W_loc : Set Vec3) (ω_skew : Sym2Field4),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ W_loc1 ∧
      (∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
        ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew x α β = 0) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
        covDerivSym2Along4 g (L_all x) ω_skew x α β =
          ∑ ρ : Fin 4,
            (lieDerivMetric4 Z_ext1 g x α ρ * covDerivVecSlot4 g L_all x ρ β -
             lieDerivMetric4 Z_ext1 g x β ρ * covDerivVecSlot4 g L_all x ρ α)) ∧
      (∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
        (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
          u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
        (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc,
          f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin m, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
          dirDeriv4 (u i) x (L_all x) = ∑ j : Fin m, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hUW_loc1_open : IsOpen (stationaryCylinder4 W_loc1) := isOpen_stationaryCylinder4 hW_loc1_open
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨hg_time, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  let q_box : (Fin 2 → ℝ) × ℝ → Vec3 := fun p => Ψ (mkFlowZ p.1 p.2)
  let pairG : Vec3 → (Fin 2 → ℝ) × ℝ := fun q => (projFlowY (G q), G q 2)
  have hpairG_cd : ContDiffOn ℝ (⊤ : ℕ∞) pairG V_q' :=
    (contDiff_projFlowY.comp_contDiffOn hG_cd).prodMk ((coordCLM3 2).contDiff.comp_contDiffOn hG_cd)
  have hq_box_maps_Vq' : MapsTo q_box (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) V_q' :=
    fun p hp => (hΨG_box p.1 hp.1 p.2 hp.2).1
  have hq_box_in_Wloc1 : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, ∀ s ∈ Ioo (-δ_ode1) δ_ode1,
      q_box (y, s) ∈ W_loc1 ∧ pairG (q_box (y, s)) = (y, s) := by
    intro y hy s hs
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_y1)
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hδ_ode1_lt]⟩
    obtain ⟨hq_Vq', hG_eq⟩ := hΨG_box y hy_y1 s hs_d1
    have hpair : pairG (q_box (y, s)) = (y, s) := by
      dsimp [pairG, q_box]; rw [hG_eq, projFlowY_mkFlowZ y s]; rfl
    rw [hW_loc1_def]
    exact ⟨⟨hq_Vq', by change pairG (q_box (y, s)) ∈ _; rw [hpair]; exact ⟨hy, hs⟩⟩, hpair⟩
  let e17 : (Fin 4 × Fin 4) ⊕ Fin 1 ≃ Fin 17 :=
    (finProdFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let b_om : Vec4 → Fin 4 → Fin 4 → ℝ :=
    fun x α β =>
      ∑ ρ : Fin 4,
        (lieDerivMetric4 Z_ext1 g x α ρ * covDerivVecSlot4 g L_all x ρ β -
         lieDerivMetric4 Z_ext1 g x β ρ * covDerivVecSlot4 g L_all x ρ α)
  have hb_om_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => b_om x α β) (stationaryCylinder4 W_loc1) := by
    intro α β
    have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
      stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
    have hsub_Vq' : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 V_q' :=
      stationaryCylinder4_mono hW_loc1_sub_Vq'
    have hπ_cd : ∀ c d : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDerivMetric4 Z_ext1 g x c d)
          (stationaryCylinder4 W_loc1) := by
      intro c d; unfold lieDerivMetric4
      refine ((ContDiffOn.sum fun ρ _ => (hZ_ext1_cd ρ).mul
        ((contDiffOn_pderiv4_top ρ hUW_amb_open (hg.smooth c d)).mono hsub_amb)).add
        (ContDiffOn.sum fun ρ _ => ((hg.smooth ρ d).mono hsub_amb).mul
          (contDiffOn_pderiv4_top c hUW_loc1_open (hZ_ext1_cd ρ)))).add
        (ContDiffOn.sum fun ρ _ => ((hg.smooth c ρ).mono hsub_amb).mul
          (contDiffOn_pderiv4_top d hUW_loc1_open (hZ_ext1_cd ρ)))
    have hdL_cd : ∀ ρ c : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVecSlot4 g L_all x ρ c)
          (stationaryCylinder4 W_loc1) := by
      intro ρ c; unfold covDerivVecSlot4
      refine (contDiffOn_pderiv4_top c hUW_loc1_open ((hL_all_cd ρ).mono hsub_Vq')).add ?_
      exact ContDiffOn.sum fun τ _ =>
        ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ρ c τ).mono hsub_amb).mul
          ((hL_all_cd τ).mono hsub_Vq')
    dsimp [b_om]
    exact ContDiffOn.sum fun ρ _ =>
      ((hπ_cd α ρ).mul (hdL_cd ρ β)).sub ((hπ_cd β ρ).mul (hdL_cd ρ α))
  have hb_om_zero_sub : ∀ x ∈ stationaryCylinder4 W_loc1, f x < f p₀ →
      ∀ α β : Fin 4, b_om x α β = 0 := by
    intro x hx hfx α β
    have hq_Vf : spatialProj4 x ∈ V_f := hVq'_sub_Vf (hW_loc1_sub_Vq' hx)
    have hf_cont_x : ContinuousAt f x :=
      hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))
    have hev_sub : Z_ext1 =ᶠ[nhds x] Z_neg := by
      filter_upwards [hUW_loc1_open.mem_nhds hx,
        hf_cont_x.preimage_mem_nhds (isOpen_Iio.mem_nhds hfx)] with z hz1 hz2
      exact hZ_ext1_agree z hz1 hz2
    have hx_Wneg : x ∈ stationaryCylinder4 W_neg := by
      have hf0_lt : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0_lt
    have hπ0 : ∀ c d : Fin 4, lieDerivMetric4 Z_ext1 g x c d = 0 := by
      intro c d
      have hdZ : ∀ μ ρ : Fin 4,
          pderiv4 μ (fun y => Z_ext1 y ρ) x = pderiv4 μ (fun y => Z_neg y ρ) x :=
        fun μ ρ => pderiv4_eq_of_eventuallyEq (hev_sub.fun_comp (fun v : Vec4 => v ρ)) μ
      unfold lieDerivMetric4
      simp_rw [hZ_ext1_agree x hx hfx, hdZ]
      exact hZ_kill.killing x hx_Wneg c d
    dsimp [b_om]; simp [hπ0]
  let A_om : (Fin 2 → ℝ) × ℝ → Fin 17 → Fin 17 → ℝ :=
    fun p i j =>
      let x := spacetimePoint4 0 (q_box p)
      match e17.symm i, e17.symm j with
      | Sum.inl (α, β), Sum.inl (γ, δ) =>
          (if δ = β then ∑ ρ : Fin 4, L_all x ρ * christoffel4 g x γ ρ α else 0) +
          (if γ = α then ∑ ρ : Fin 4, L_all x ρ * christoffel4 g x δ ρ β else 0)
      | Sum.inl (α, β), Sum.inr _ => b_om x α β
      | Sum.inr _, _ => 0
  have hA_om_cd : ∀ i j : Fin 17,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_om p i j)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
    intro i j
    have hsub_mid_1 : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ := fun p hp =>
      ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_mid_le_y1),
       ⟨by linarith [hp.2.1, hδ_ode1_lt], by linarith [hp.2.2, hδ_ode1_lt]⟩⟩
    have hx_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) :=
      contDiff_spacetimePoint4_zero.comp_contDiffOn (hq_box_cd.mono hsub_mid_1)
    have hx_maps_W1 : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_loc1) :=
      fun p hp => by simpa [stationaryCylinder4] using (hq_box_in_Wloc1 p.1 hp.1 p.2 hp.2).1
    have hx_maps_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 V_q') :=
      fun _ hp => hW_loc1_sub_Vq' (hx_maps_W1 hp)
    have hx_maps_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_amb) :=
      fun _ hp => hV_f_sub (hVq'_sub_Vf (hx_maps_Vq' hp))
    dsimp only [A_om]
    cases e17.symm i with
    | inl ab =>
      rcases ab with ⟨α, β⟩
      cases e17.symm j with
      | inl gd =>
        rcases gd with ⟨γ, δ⟩
        dsimp only
        refine ContDiffOn.add ?_ ?_
        · split_ifs
          · exact ContDiffOn.sum fun ρ _ =>
              ((hL_all_cd ρ).comp hx_cd hx_maps_Vq').mul
                ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb γ ρ α).comp
                  hx_cd hx_maps_amb)
          · exact contDiffOn_const
        · split_ifs
          · exact ContDiffOn.sum fun ρ _ =>
              ((hL_all_cd ρ).comp hx_cd hx_maps_Vq').mul
                ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb δ ρ β).comp
                  hx_cd hx_maps_amb)
          · exact contDiffOn_const
      | inr _ => dsimp only; exact (hb_om_cd α β).comp hx_cd hx_maps_W1
    | inr _ => dsimp only; exact contDiffOn_const
  obtain ⟨r_ode2, δ_ode2, hr_ode2_pos, hδ_ode2_pos, hδ_ode2_lt, hball_ode2, hfund2⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_y_mid_pos)
      hδ_ode1_pos hA_om_cd
  let s_m2 : ℝ := -δ_ode2 / 2
  have hs_m2_mem : s_m2 ∈ Ioo (-δ_ode2) δ_ode2 :=
    ⟨by dsimp [s_m2]; linarith, by dsimp [s_m2]; linarith⟩
  have hs_m2_d1 : s_m2 ∈ Ioo (-δ₁) δ₁ :=
    ⟨by linarith [hs_m2_mem.1, hδ_ode2_lt, hδ_ode1_lt],
     by linarith [hs_m2_mem.2, hδ_ode2_lt, hδ_ode1_lt]⟩
  obtain ⟨Φ_om, hΦ_om_cd, hΦ_om_init, hΦ_om_ode⟩ :=
    hfund2 δ_ode2 s_m2 hδ_ode2_pos le_rfl hs_m2_mem
  have hf_sm2_lt0 : f (spacetimePoint4 0 (q_box (0, s_m2))) < f p₀ := by
    have h0_eq : f (spacetimePoint4 0 (q_box (0, 0))) = f p₀ := by
      have hmk0 : mkFlowZ 0 0 = 0 := by ext k; fin_cases k <;> rfl
      dsimp [q_box, p₀]; rw [hmk0, hΨ0]
    rw [← h0_eq]
    exact hf_strict_mono 0 (mem_ball_self hr_y1_pos) hs_m2_d1 ⟨by linarith, by linarith⟩
      (by dsimp [s_m2]; linarith)
  have hf_sm2_cont : ContinuousAt (fun y => f (spacetimePoint4 0 (q_box (y, s_m2)))) 0 := by
    have hpair_cont : ContinuousAt (fun y : Fin 2 → ℝ => (y, s_m2)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have h0_mem : ((0 : Fin 2 → ℝ), s_m2) ∈ ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ :=
      ⟨mem_ball_self hr_y1_pos, hs_m2_d1⟩
    have hqb_cont : ContinuousAt q_box (0, s_m2) :=
      hq_box_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds h0_mem)
    have hq0_Vf : q_box (0, s_m2) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' h0_mem)
    have hf0_cont : ContinuousAt (fun q => f (spacetimePoint4 0 q)) (q_box (0, s_m2)) :=
      (hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq0_Vf))).comp
        contDiff_spacetimePoint4_zero.continuous.continuousAt
    exact ContinuousAt.comp (g := fun q => f (spacetimePoint4 0 q))
      (f := fun y => q_box (y, s_m2)) hf0_cont
      (ContinuousAt.comp (g := q_box) (f := fun y => (y, s_m2)) hqb_cont hpair_cont)
  obtain ⟨r_sm2, hr_sm2_pos, hr_sm2_lt⟩ :=
    Metric.eventually_nhds_iff.mp (hf_sm2_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_sm2_lt0))
  let r_y : ℝ := min r_ode2 (r_sm2 / 2)
  have hr_y_pos : 0 < r_y := lt_min hr_ode2_pos (half_pos hr_sm2_pos)
  let k_aux : Fin 17 := e17 (Sum.inr 0)
  let w_sol17 : (Fin 2 → ℝ) × ℝ → (Fin 17 → ℝ) := Φ_om k_aux
  have hw_sol17_aux : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode2, ∀ s ∈ Ioo (-δ_ode2) δ_ode2,
      w_sol17 (y, s) k_aux = 1 := by
    intro y hy s hs
    have hd0 : ∀ τ ∈ Ioo (-δ_ode2) δ_ode2, HasDerivAt (fun u => w_sol17 (y, u) k_aux) 0 τ := by
      intro τ hτ
      have hode := hΦ_om_ode k_aux y hy τ hτ k_aux
      have hA0 : ∑ j : Fin 17, A_om (y, τ) k_aux j * Φ_om k_aux (y, τ) j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp [A_om, k_aux]; rw [e17.symm_apply_apply]; simp
      rwa [hA0] at hode
    have heq : w_sol17 (y, s) k_aux = w_sol17 (y, s_m2) k_aux := by
      refine (convex_Ioo (-δ_ode2) δ_ode2).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd0 τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => ?_) hs hs_m2_mem
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd0 τ hτ).differentiableAt]
      ext1; simpa using (hd0 τ hτ).deriv
    rw [heq]; dsimp [w_sol17]; rw [hΦ_om_init k_aux y hy]; simp [basisVecFin]
  let W_loc : Set Vec3 :=
    {q ∈ V_q' | pairG q ∈ ball (0 : Fin 2 → ℝ) r_y ×ˢ Ioo (-δ_ode2) δ_ode2}
  have hW_loc_open : IsOpen W_loc :=
    hpairG_cd.continuousOn.isOpen_inter_preimage hV_q' (isOpen_ball.prod isOpen_Ioo)
  have hq0_Wloc : q₀ ∈ W_loc := by
    refine ⟨hq0_Vq', ?_⟩
    dsimp [pairG]; rw [hGq0]
    have hpy0 : projFlowY 0 = 0 := by ext j; fin_cases j <;> rfl
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hpy0, hz20]; exact ⟨mem_ball_self hr_y_pos, ⟨by linarith, by linarith⟩⟩
  have hW_loc_sub_W1 : W_loc ⊆ W_loc1 := by
    intro q hq; rw [hW_loc1_def]
    refine ⟨hq.1, ?_, ?_⟩
    · exact hball_ode2 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hq.2.1) (min_le_left _ _)))
    · exact ⟨by linarith [hq.2.2.1, hδ_ode2_lt], by linarith [hq.2.2.2, hδ_ode2_lt]⟩
  let ω_skew : Sym2Field4 :=
    fun x α β => w_sol17 (pairG (spatialProj4 x)) (e17 (Sum.inl (α, β)))
  have hωs_time : ∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
      ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β :=
    fun _ _ _ _ _ => rfl
  have hωs_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc) := by
    intro α β
    have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => pairG (spatialProj4 x))
        (stationaryCylinder4 W_loc) :=
      (hpairG_cd.mono (fun _ hq => hq.1)).comp contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
    have hsub2 : ball (0 : Fin 2 → ℝ) r_y ×ˢ Ioo (-δ_ode2) δ_ode2 ⊆
        ball (0 : Fin 2 → ℝ) r_ode2 ×ˢ Ioo (-δ_ode2) δ_ode2 :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) (min_le_left _ _)), hp.2⟩
    exact ((hΦ_om_cd k_aux (e17 (Sum.inl (α, β)))).mono hsub2).comp hp_cd (fun _ hx => hx.2)
  have hw_sol17_inl_ode : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode2, ∀ s ∈ Ioo (-δ_ode2) δ_ode2,
      ∀ α β : Fin 4,
        HasDerivAt (fun τ => w_sol17 (y, τ) (e17 (Sum.inl (α, β))))
          ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
                w_sol17 (y, s) (e17 (Sum.inl (τ, β))) +
               christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
                w_sol17 (y, s) (e17 (Sum.inl (α, τ))))) +
            b_om (spacetimePoint4 0 (q_box (y, s))) α β) s := by
    intro y hy s hs α β
    have hode := hΦ_om_ode k_aux y hy s hs (e17 (Sum.inl (α, β)))
    have hrhs : (∑ j : Fin 17, A_om (y, s) (e17 (Sum.inl (α, β))) j * w_sol17 (y, s) j) =
        (∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
            (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
              w_sol17 (y, s) (e17 (Sum.inl (τ, β))) +
             christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
              w_sol17 (y, s) (e17 (Sum.inl (α, τ))))) +
          b_om (spacetimePoint4 0 (q_box (y, s))) α β := by
      rw [← e17.sum_comp, Fintype.sum_sum_type]
      have h1 : (∑ gd : Fin 4 × Fin 4,
          A_om (y, s) (e17 (Sum.inl (α, β))) (e17 (Sum.inl gd)) *
            w_sol17 (y, s) (e17 (Sum.inl gd))) =
          ∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
            (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
              w_sol17 (y, s) (e17 (Sum.inl (τ, β))) +
             christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
              w_sol17 (y, s) (e17 (Sum.inl (α, τ)))) := by
        rw [Fintype.sum_prod_type]
        have hs1 : ∀ γ δ : Fin 4,
            A_om (y, s) (e17 (Sum.inl (α, β))) (e17 (Sum.inl (γ, δ))) *
              w_sol17 (y, s) (e17 (Sum.inl (γ, δ))) =
            ((if δ = β then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α else 0) +
             (if γ = α then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β else 0)) *
              w_sol17 (y, s) (e17 (Sum.inl (γ, δ))) := by
          intro γ δ; dsimp [A_om]; rw [e17.symm_apply_apply, e17.symm_apply_apply]
        simp_rw [hs1, add_mul, Finset.sum_add_distrib]
        have hleft : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (if δ = β then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α else 0) *
              w_sol17 (y, s) (e17 (Sum.inl (γ, δ)))) =
            ∑ γ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α) *
              w_sol17 (y, s) (e17 (Sum.inl (γ, β))) :=
          Finset.sum_congr rfl fun γ _ => by simp
        have hright : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (if γ = α then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β else 0) *
              w_sol17 (y, s) (e17 (Sum.inl (γ, δ)))) =
            ∑ δ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β) *
              w_sol17 (y, s) (e17 (Sum.inl (α, δ))) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ _ => by simp
        rw [hleft, hright]; simp only [Fin.sum_univ_four]; ring
      have h2 : (∑ u : Fin 1,
          A_om (y, s) (e17 (Sum.inl (α, β))) (e17 (Sum.inr u)) *
            w_sol17 (y, s) (e17 (Sum.inr u))) =
          b_om (spacetimePoint4 0 (q_box (y, s))) α β := by
        rw [Fin.sum_univ_one]
        change A_om (y, s) (e17 (Sum.inl (α, β))) k_aux * w_sol17 (y, s) k_aux = _
        rw [hw_sol17_aux y hy s hs, mul_one]
        dsimp [A_om, k_aux]; rw [e17.symm_apply_apply, e17.symm_apply_apply]
      rw [h1, h2]
    rwa [hrhs] at hode
  have hωs_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L_all x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext1 g x α ρ * covDerivVecSlot4 g L_all x ρ β -
           lieDerivMetric4 Z_ext1 g x β ρ * covDerivVecSlot4 g L_all x ρ α) := by
    intro x hx α β
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs : s ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hball_ode2 hy_ode2
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy_mid) hr_y_mid_le_y1)
    have hs_mid : s ∈ Ioo (-δ_ode1) δ_ode1 :=
      ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hδ_ode2_lt]⟩
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs_mid.1, hδ_ode1_lt], by linarith [hs_mid.2, hδ_ode1_lt]⟩
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W.1]
    have hγ_d := hΨ_s_deriv y hy_y1 s hs_d1
    have hev_curve : (fun τ => ω_skew (spacetimePoint4 0 (q_box (y, τ))) α β) =ᶠ[nhds s]
        (fun τ => w_sol17 (y, τ) (e17 (Sum.inl (α, β)))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      have hτ_mid : τ ∈ Ioo (-δ_ode1) δ_ode1 :=
        ⟨by linarith [hτ.1, hδ_ode2_lt], by linarith [hτ.2, hδ_ode2_lt]⟩
      dsimp [ω_skew]; rw [spatialProj4_spacetimePoint4, (hq_box_in_Wloc1 y hy_mid τ hτ_mid).2]
    have hωs_s_deriv := (hw_sol17_inl_ode y hy_ode2 s hs α β).congr_of_eventuallyEq hev_curve
    have hx_eq : x = spacetimePoint4 (x 0) (q_box (y, s)) := by
      rw [hqb_ys]; exact (spacetimePoint4_eta x).symm
    have hUW_loc_open : IsOpen (stationaryCylinder4 W_loc) := isOpen_stationaryCylinder4 hW_loc_open
    have hωs_diff : DifferentiableAt ℝ (fun z => ω_skew z α β)
        (spacetimePoint4 (x 0) (q_box (y, s))) := by
      rw [← hx_eq]
      exact (((hωs_cd α β).contDiffAt (hUW_loc_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hchain := hasDerivAt_fiber_of_time_indep hW_loc_open
      (fun r hr τ => hωs_time r hr τ α β)
      (by dsimp [q_box] at hqb_ys; rw [hqb_ys]; exact hq_W) hγ_d (x 0) hωs_diff
    have heq_d := hchain.unique hωs_s_deriv
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_W.1)
    have hLx : L_all (spacetimePoint4 0 q) = L_all x := by
      conv_rhs => rw [hxt, hL_all_time q (x 0)]
    have hcx : ∀ τ ρ c : Fin 4,
        christoffel4 g (spacetimePoint4 0 q) τ ρ c = christoffel4 g x τ ρ c := by
      intro τ ρ c; conv_rhs => rw [hxt, hchris_time q hq_amb (x 0)]
    have hbx : b_om (spacetimePoint4 0 q) α β = b_om x α β := by
      dsimp [b_om]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hπ_t : ∀ c d : Fin 4,
          lieDerivMetric4 Z_ext1 g (spacetimePoint4 0 q) c d = lieDerivMetric4 Z_ext1 g x c d := by
        intro c d; conv_rhs => rw [hxt]
        unfold lieDerivMetric4
        have hq_W1 : q ∈ W_loc1 := hW_loc_sub_W1 hq_W
        rw [hZ_ext1_time q hq_W1 (x 0), hg_time q hq_amb (x 0)]
        have hdg_t : ∀ r : Fin 4,
            pderiv4 r (fun w => g w c d) (spacetimePoint4 (x 0) q) =
              pderiv4 r (fun w => g w c d) (spacetimePoint4 0 q) := by
          intro r
          refine pderiv4_spacetimePoint4_eq_of_time_indep hW_amb ?_
            (fun q' hq' τ => by rw [hg_time q' hq' τ]) hq_amb (x 0) r
          intro q' hq'
          exact (((hg.smooth c d).contDiffAt
            (hUW_amb_open.mem_nhds (by simpa [stationaryCylinder4] using hq'))).of_le
            (by simp)).differentiableAt one_ne_zero
        have hdZ_t : ∀ u r : Fin 4,
            pderiv4 u (fun w => Z_ext1 w r) (spacetimePoint4 (x 0) q) =
              pderiv4 u (fun w => Z_ext1 w r) (spacetimePoint4 0 q) := by
          intro u r
          refine pderiv4_spacetimePoint4_eq_of_time_indep hW_loc1_open ?_
            (fun q' hq' τ => congr_fun (hZ_ext1_time q' hq' τ) r) hq_W1 (x 0) u
          intro q' hq'
          exact (((hZ_ext1_cd r).contDiffAt
            (hUW_loc1_open.mem_nhds (by simpa [stationaryCylinder4] using hq'))).of_le
            (by simp)).differentiableAt one_ne_zero
        simp_rw [hdg_t, hdZ_t]
      have hdL_t : ∀ c : Fin 4,
          covDerivVecSlot4 g L_all (spacetimePoint4 0 q) ρ c = covDerivVecSlot4 g L_all x ρ c := by
        intro c; conv_rhs => rw [hxt]
        unfold covDerivVecSlot4
        have hdL : pderiv4 c (fun w => L_all w ρ) (spacetimePoint4 (x 0) q) =
            pderiv4 c (fun w => L_all w ρ) (spacetimePoint4 0 q) := by
          refine pderiv4_spacetimePoint4_eq_of_time_indep hV_q' ?_
            (fun q' _ τ => congr_fun (hL_all_time q' τ) ρ) hq_W.1 (x 0) c
          intro q' hq'
          exact (((hL_all_cd ρ).contDiffAt
            ((isOpen_stationaryCylinder4 hV_q').mem_nhds
              (by simpa [stationaryCylinder4] using hq'))).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [hdL, hL_all_time q (x 0)]; simp_rw [hchris_time q hq_amb (x 0)]
      rw [hπ_t α ρ, hπ_t β ρ, hdL_t β, hdL_t α]
    have hωs_val : ∀ γ δ : Fin 4,
        w_sol17 (y, s) (e17 (Sum.inl (γ, δ))) = ω_skew x γ δ := fun _ _ => rfl
    have hΨ_ys : Ψ (mkFlowZ y s) = q := hqb_ys
    have hx_eq' : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    dsimp [q_box] at heq_d
    rw [hΨ_ys, ← hx_eq'] at heq_d
    simp_rw [hLx, hcx, hbx, hωs_val] at heq_d
    unfold covDerivSym2Along4; dsimp [b_om] at heq_d
    simp only [Fin.sum_univ_four] at heq_d ⊢; linarith
  have hωs_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      ω_skew x β α = -ω_skew x α β := by
    intro x hx α β
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hball_ode2 hy_ode2
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy_mid) hr_y_mid_le_y1)
    let e16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
    let A16 : ℝ → Fin 16 → Fin 16 → ℝ := fun s i j =>
      let x0 := spacetimePoint4 0 (q_box (y, s))
      let ab := e16.symm i
      let gd := e16.symm j
      (if gd.2 = ab.2 then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 gd.1 ρ ab.1 else 0) +
      (if gd.1 = ab.1 then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 gd.2 ρ ab.2 else 0)
    have hA16_cont : ∀ i j : Fin 16, ContinuousOn (fun s => A16 s i j) (Ioo (-δ_ode2) δ_ode2) := by
      intro i j
      have hp_c : ContinuousOn (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) := by
        have h1 : ContinuousOn (fun s : ℝ => (y, s)) (Ioo (-δ_ode2) δ_ode2) :=
          continuousOn_const.prodMk continuousOn_id
        exact contDiff_spacetimePoint4_zero.continuous.comp_continuousOn
          (hq_box_cd.continuousOn.comp h1 fun s hs =>
            ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
                     by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩⟩)
      have hp_Vq' : MapsTo (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) (stationaryCylinder4 V_q') := fun s hs => by
        simpa [stationaryCylinder4] using hq_box_maps_Vq'
          ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
                   by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩⟩
      have hp_amb : MapsTo (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) (stationaryCylinder4 W_amb) := fun s hs =>
        hV_f_sub (hVq'_sub_Vf (hp_Vq' hs))
      dsimp only [A16]
      refine ContinuousOn.add ?_ ?_
      · split_ifs
        · exact continuousOn_finsetSum _ fun ρ _ =>
            ((hL_all_cd ρ).continuousOn.comp hp_c hp_Vq').mul
              ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb _ ρ _).continuousOn.comp
                hp_c hp_amb)
        · exact continuousOn_const
      · split_ifs
        · exact continuousOn_finsetSum _ fun ρ _ =>
            ((hL_all_cd ρ).continuousOn.comp hp_c hp_Vq').mul
              ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb _ ρ _).continuousOn.comp
                hp_c hp_amb)
        · exact continuousOn_const
    let u_sym : ℝ → (Fin 16 → ℝ) := fun s i =>
      let ab := e16.symm i
      w_sol17 (y, s) (e17 (Sum.inl (ab.1, ab.2))) +
      w_sol17 (y, s) (e17 (Sum.inl (ab.2, ab.1)))
    have hu_sym_init : u_sym s_m2 = (fun _ => 0) := by
      ext i; dsimp [u_sym, w_sol17]; rw [hΦ_om_init k_aux y hy_ode2]
      have hne1 : e17 (Sum.inl ((e16.symm i).1, (e16.symm i).2)) ≠ k_aux := by
        intro h; exact Sum.inl_ne_inr (e17.injective h)
      have hne2 : e17 (Sum.inl ((e16.symm i).2, (e16.symm i).1)) ≠ k_aux := by
        intro h; exact Sum.inl_ne_inr (e17.injective h)
      simp [basisVecFin, hne1, hne2]
    have hu_sym_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ i : Fin 16,
        HasDerivAt (fun τ => u_sym τ i) (∑ j : Fin 16, A16 s i j * u_sym s j) s := by
      intro s hs i
      rcases hab : e16.symm i with ⟨a, b⟩
      have hfn : (fun τ => u_sym τ i) =
          fun τ => w_sol17 (y, τ) (e17 (Sum.inl (a, b))) +
            w_sol17 (y, τ) (e17 (Sum.inl (b, a))) := by
        ext τ; dsimp [u_sym]; rw [hab]
      rw [hfn]
      have hadd := (hw_sol17_inl_ode y hy_ode2 s hs a b).add
        (hw_sol17_inl_ode y hy_ode2 s hs b a)
      have hb_cancel :
          b_om (spacetimePoint4 0 (q_box (y, s))) a b +
            b_om (spacetimePoint4 0 (q_box (y, s))) b a = 0 := by
        dsimp [b_om]; simp only [Fin.sum_univ_four]; ring
      have hrhs :
          ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ a *
                w_sol17 (y, s) (e17 (Sum.inl (τ, b))) +
               christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ b *
                w_sol17 (y, s) (e17 (Sum.inl (a, τ))))) +
            b_om (spacetimePoint4 0 (q_box (y, s))) a b) +
          ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ b *
                w_sol17 (y, s) (e17 (Sum.inl (τ, a))) +
               christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ a *
                w_sol17 (y, s) (e17 (Sum.inl (b, τ))))) +
            b_om (spacetimePoint4 0 (q_box (y, s))) b a) =
          ∑ j : Fin 16, A16 s i j * u_sym s j := by
        rw [← e16.sum_comp, Fintype.sum_prod_type]
        have hsj : ∀ γ δ : Fin 4,
            A16 s i (e16 (γ, δ)) * u_sym s (e16 (γ, δ)) =
              ((if δ = b then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                  christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ a else 0) +
               (if γ = a then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                  christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ b else 0)) *
              (w_sol17 (y, s) (e17 (Sum.inl (γ, δ))) +
               w_sol17 (y, s) (e17 (Sum.inl (δ, γ)))) := by
          intro γ δ; dsimp [A16, u_sym]; rw [hab, e16.symm_apply_apply]
        simp_rw [hsj, add_mul, Finset.sum_add_distrib]
        have hleft : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (if δ = b then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ a else 0) *
              (w_sol17 (y, s) (e17 (Sum.inl (γ, δ))) +
               w_sol17 (y, s) (e17 (Sum.inl (δ, γ))))) =
            ∑ γ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ a) *
              (w_sol17 (y, s) (e17 (Sum.inl (γ, b))) +
               w_sol17 (y, s) (e17 (Sum.inl (b, γ)))) :=
          Finset.sum_congr rfl fun γ _ => by simp
        have hright : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (if γ = a then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ b else 0) *
              (w_sol17 (y, s) (e17 (Sum.inl (γ, δ))) +
               w_sol17 (y, s) (e17 (Sum.inl (δ, γ))))) =
            ∑ δ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ b) *
              (w_sol17 (y, s) (e17 (Sum.inl (a, δ))) +
               w_sol17 (y, s) (e17 (Sum.inl (δ, a)))) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ _ => by simp
        rw [hleft, hright]
        have hbc := hb_cancel
        simp only [Fin.sum_univ_four] at hbc ⊢
        linarith
      rwa [hrhs] at hadd
    have hu0_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ i : Fin 16,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (∑ j : Fin 16, A16 s i j * (0 : ℝ)) s := by
      intro s _ _; simp only [mul_zero, Finset.sum_const_zero]; exact hasDerivAt_const s 0
    have heq0 := linear_ode_fin_unique_on_Ioo hs_m2_mem hA16_cont hu_sym_init
      hu_sym_ode hu0_ode s₁ hs₁
    have hi_eq := congr_fun heq0 (e16 (α, β))
    dsimp [u_sym] at hi_eq; rw [e16.symm_apply_apply] at hi_eq
    change ω_skew x α β + ω_skew x β α = 0 at hi_eq; linarith
  have hωs_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f p₀ → ∀ α β : Fin 4, ω_skew x α β = 0 := by
    intro x hx hfx_lt α β
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hball_ode2 hy_ode2
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy_mid) hr_y_mid_le_y1)
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W.1]
    have hf0_q_lt : f (spacetimePoint4 0 (q_box (y, s₁))) < f p₀ := by
      rw [hqb_ys1]
      have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
      rw [← hf_time q (hVq'_sub_Vf hq_W.1) (x 0), ← hxt]; exact hfx_lt
    have hf0_sm2_lt : f (spacetimePoint4 0 (q_box (y, s_m2))) < f p₀ := by
      have hy_sm2 : dist y 0 < r_sm2 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm2_pos)
      exact hr_sm2_lt hy_sm2
    let s_top : ℝ := max s_m2 s₁
    have hs_top_mem : s_top ∈ Ioo (-δ_ode2) δ_ode2 :=
      ⟨lt_of_lt_of_le hs_m2_mem.1 (le_max_left _ _), max_lt hs_m2_mem.2 hs₁.2⟩
    have hf_stop_lt : f (spacetimePoint4 0 (q_box (y, s_top))) < f p₀ := by
      rcases max_choice s_m2 s₁ with htop | htop <;> rw [show s_top = _ from htop]
      · exact hf0_sm2_lt
      · exact hf0_q_lt
    have hstop_d1 : s_top ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs_top_mem.1, hδ_ode2_lt, hδ_ode1_lt],
       by linarith [hs_top_mem.2, hδ_ode2_lt, hδ_ode1_lt]⟩
    have hf_curve_cont : ContinuousAt (fun τ => f (spacetimePoint4 0 (q_box (y, τ)))) s_top := by
      have hp_cont : ContinuousAt (fun τ : ℝ => (y, τ)) s_top :=
        continuousAt_const.prodMk continuousAt_id
      have hqb_c : ContinuousAt q_box (y, s_top) :=
        hq_box_cd.continuousOn.continuousAt
          ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy_y1, hstop_d1⟩)
      have hq_Vf : q_box (y, s_top) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hstop_d1⟩)
      have hf0_c : ContinuousAt (fun r => f (spacetimePoint4 0 r)) (q_box (y, s_top)) :=
        (hf_cd.continuousOn.continuousAt
          (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).comp
          contDiff_spacetimePoint4_zero.continuous.continuousAt
      exact (hf0_c.comp hqb_c).comp hp_cont
    obtain ⟨r_t, hr_t_pos, hr_t_lt⟩ :=
      Metric.eventually_nhds_iff.mp (hf_curve_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_stop_lt))
    let s_hi : ℝ := s_top + min (r_t / 2) ((δ_ode2 - s_top) / 2)
    have hs_hi_gt : s_top < s_hi := by
      have : 0 < min (r_t / 2) ((δ_ode2 - s_top) / 2) :=
        lt_min (half_pos hr_t_pos) (by linarith [hs_top_mem.2])
      dsimp [s_hi]; linarith
    have hs_hi_lt : s_hi < δ_ode2 := by
      have : min (r_t / 2) ((δ_ode2 - s_top) / 2) ≤ (δ_ode2 - s_top) / 2 := min_le_right _ _
      dsimp [s_hi]; linarith [hs_top_mem.2]
    have hf_shi_lt : f (spacetimePoint4 0 (q_box (y, s_hi))) < f p₀ := by
      apply hr_t_lt
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_hi_gt)]
      have : s_hi - s_top ≤ r_t / 2 := by
        dsimp [s_hi]; linarith [min_le_left (r_t / 2) ((δ_ode2 - s_top) / 2)]
      linarith
    have hsub_f_lt : ∀ s ∈ Ioo (-δ_ode2) s_hi,
        f (spacetimePoint4 0 (q_box (y, s))) < f p₀ := by
      intro s hs
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
         by linarith [hs.2, hs_hi_lt, hδ_ode2_lt, hδ_ode1_lt]⟩
      have hshi_d1 : s_hi ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hs.2, hδ_ode2_lt, hδ_ode1_lt],
         by linarith [hs_hi_lt, hδ_ode2_lt, hδ_ode1_lt]⟩
      exact lt_trans (hf_strict_mono y hy_y1 hs_d1 hshi_d1 hs.2) hf_shi_lt
    let u_const : ℝ → (Fin 17 → ℝ) := fun _ => basisVecFin 17 k_aux
    have hinit17 : w_sol17 (y, s_m2) = u_const s_m2 := hΦ_om_init k_aux y hy_ode2
    have hu_const_ode : ∀ s ∈ Ioo (-δ_ode2) s_hi, ∀ i : Fin 17,
        HasDerivAt (fun τ => u_const τ i) (∑ j : Fin 17, A_om (y, s) i j * u_const s j) s := by
      intro s hs i
      have hs_mid : s ∈ Ioo (-δ_ode1) δ_ode1 :=
        ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hs_hi_lt, hδ_ode2_lt]⟩
      have hxs_W1 : spacetimePoint4 0 (q_box (y, s)) ∈ stationaryCylinder4 W_loc1 := by
        simpa [stationaryCylinder4] using (hq_box_in_Wloc1 y hy_mid s hs_mid).1
      have hsum0 : ∑ j : Fin 17, A_om (y, s) i j * u_const s j = 0 := by
        dsimp [u_const]
        rw [Finset.sum_eq_single k_aux]
        · simp only [basisVecFin, ↓reduceIte, mul_one]; dsimp [A_om, k_aux]
          cases e17.symm i with
          | inl ab =>
            rcases ab with ⟨a, b⟩; rw [e17.symm_apply_apply]
            exact hb_om_zero_sub _ hxs_W1 (hsub_f_lt s hs) a b
          | inr _ => rfl
        · intro j _ hj; simp [basisVecFin, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum0]; exact hasDerivAt_const s _
    have hA17_cont : ∀ i j : Fin 17, ContinuousOn (fun s => A_om (y, s) i j) (Ioo (-δ_ode2) s_hi) := by
      intro i j
      have hp_c : ContinuousOn (fun s : ℝ => (y, s)) (Ioo (-δ_ode2) s_hi) :=
        continuousOn_const.prodMk continuousOn_id
      exact (hA_om_cd i j).continuousOn.comp hp_c fun s hs =>
        ⟨hy_mid, ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hs_hi_lt, hδ_ode2_lt]⟩⟩
    have hsm2_in : s_m2 ∈ Ioo (-δ_ode2) s_hi :=
      ⟨hs_m2_mem.1, lt_of_le_of_lt (le_max_left _ _) hs_hi_gt⟩
    have hs1_in : s₁ ∈ Ioo (-δ_ode2) s_hi :=
      ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
    have heq17 := linear_ode_fin_unique_on_Ioo hsm2_in hA17_cont hinit17
      (fun s hs i => hΦ_om_ode k_aux y hy_ode2 s ⟨hs.1, lt_trans hs.2 hs_hi_lt⟩ i)
      hu_const_ode s₁ hs1_in
    have hi_eq := congr_fun heq17 (e17 (Sum.inl (α, β)))
    have hne : e17 (Sum.inl (α, β)) ≠ k_aux := by
      intro h; exact Sum.inl_ne_inr (e17.injective h)
    dsimp [u_const] at hi_eq
    change ω_skew x α β = basisVecFin 17 k_aux (e17 (Sum.inl (α, β))) at hi_eq
    rw [hi_eq]; simp [basisVecFin, hne]
  have htransport_zero :
      ∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
        (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
          u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
        (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc, f x < f p₀ → ∀ i : Fin m, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
          dirDeriv4 (u i) x (L_all x) = ∑ j : Fin m, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0 := by
    intro m u A hu_diff hu_time hA_cont hu_sub hu_ode x hx i
    have hUW_loc_open : IsOpen (stationaryCylinder4 W_loc) := isOpen_stationaryCylinder4 hW_loc_open
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hball_ode2 hy_ode2
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy_mid) hr_y_mid_le_y1)
    have hqb_Wloc : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, q_box (y, s) ∈ W_loc := by
      intro s hs
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
         by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩
      obtain ⟨hq_Vq', hG_eq⟩ := hΨG_box y hy_y1 s hs_d1
      refine ⟨hq_Vq', ?_⟩
      dsimp [pairG, q_box]; rw [hG_eq, projFlowY_mkFlowZ y s]; exact ⟨hy, hs⟩
    let u_s : ℝ → (Fin m → ℝ) := fun s k => u k (spacetimePoint4 0 (q_box (y, s)))
    let A_s : ℝ → Fin m → Fin m → ℝ := fun s k l => A (spacetimePoint4 0 (q_box (y, s))) k l
    have hA_s_cont : ∀ k l : Fin m, ContinuousOn (fun s => A_s s k l) (Ioo (-δ_ode2) δ_ode2) := by
      intro k l
      have hcurve_c : ContinuousOn (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) :=
        contDiff_spacetimePoint4_zero.continuous.comp_continuousOn
          (hq_box_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun s hs => ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
                                 by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩⟩)
      exact (hA_cont k l).comp hcurve_c fun s hs =>
        by simpa [stationaryCylinder4] using hqb_Wloc s hs
    have hu_s_init : u_s s_m2 = (fun _ => 0) := by
      ext k; dsimp [u_s]
      have hy_sm2 : dist y 0 < r_sm2 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm2_pos)
      exact hu_sub _ (by simpa [stationaryCylinder4] using hqb_Wloc s_m2 hs_m2_mem)
        (hr_sm2_lt hy_sm2) k
    have hu_s_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ k : Fin m,
        HasDerivAt (fun τ => u_s τ k) (∑ l : Fin m, A_s s k l * u_s s l) s := by
      intro s hs k
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
         by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩
      have hxs : spacetimePoint4 0 (q_box (y, s)) ∈ stationaryCylinder4 W_loc :=
        by simpa [stationaryCylinder4] using hqb_Wloc s hs
      have hdiff : DifferentiableAt ℝ (u k) (spacetimePoint4 0 (q_box (y, s))) :=
        (hu_diff k).differentiableAt (hUW_loc_open.mem_nhds hxs)
      have hd := hasDerivAt_fiber_of_time_indep hW_loc_open (hu_time k) (hqb_Wloc s hs)
        (hΨ_s_deriv y hy_y1 s hs_d1) 0 hdiff
      change HasDerivAt (fun τ => u_s τ k)
        (dirDeriv4 (u k) (spacetimePoint4 0 (q_box (y, s)))
          (L_all (spacetimePoint4 0 (q_box (y, s))))) s at hd
      rwa [hu_ode _ hxs k] at hd
    have hu0_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ k : Fin m,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (∑ l : Fin m, A_s s k l * (0 : ℝ)) s := by
      intro s _ _; simp only [mul_zero, Finset.sum_const_zero]; exact hasDerivAt_const s 0
    have heq0 := linear_ode_fin_unique_on_Ioo hs_m2_mem hA_s_cont hu_s_init
      hu_s_ode hu0_ode s₁ hs₁
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W.1]
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    rw [hxt, hu_time i q hq_W (x 0), ← hqb_ys1]
    exact congr_fun heq0 i
  exact ⟨W_loc, ω_skew, hW_loc_open, hq0_Wloc, hW_loc_sub_W1, hωs_cd, hωs_time,
    hωs_agree, hωs_skew, hωs_transport, htransport_zero⟩

/-- Transverse `T`-invariant geodesic flowbox and smooth extension of a sublevel Killing field
`Z_neg` (commuting with `T = ∂₀`) across `{f = f(0, q₀)}` via the Jacobi equation `(2.3)` and
auxiliary 2-form transport equation `(2.9)` of Ionescu–Klainerman (`J. Amer. Math. Soc.` 26
(2013), §2.1, Proposition 2.9). -/
lemma exists_transverse_geodesic_killing_extension_candidates
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_neg, lieBracket4 stationaryVec4 Z_neg x = 0) :
    ∃ (W_loc : Set Vec3) (L Z_ext : VecField4) (ω_skew : Sym2Field4),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ V_f ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
        ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew x α β = 0) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
        covDerivSym2Along4 g (L x) ω_skew x α β =
          ∑ ρ : Fin 4,
            (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
             lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α)) ∧
      (∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
        (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
          u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
        (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc,
          f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin m, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
          dirDeriv4 (u i) x (L x) = ∑ j : Fin m, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L (spacetimePoint4 0 q₀)) := by
  obtain ⟨V_q', Ψ, G, L_all, r_y1, δ₁, hV_q'_open, hq0_Vq', hVq'_sub_Vf,
      hr_y1_pos, hδ₁_pos, hΨ0, hGq0, hG_cd, hq_box_cd, hΨG_box, hΨG,
      hL_all_cd, hL_all_time, hL_all_geod, hΨ_s_deriv, hf_strict_mono, hLf_pos⟩ :=
    exists_stationary_transverse_geodesic_flowbox hW_amb hV_f hV_f_sub hg hT_kill hq₀
      hf_cd hf_stat hf_grad
  obtain ⟨r_y_mid, δ_ode1, W_loc1, Z_ext1, hr_y_mid_pos, hr_y_mid_le_y1,
      hδ_ode1_pos, hδ_ode1_lt, hW_loc1_def, hW_loc1_open, _, hW_loc1_sub_Vq',
      hZ_ext1_cd, hZ_ext1_time, hZ_ext1_agree, hZ_ext1_jacobi⟩ :=
    exists_jacobi_killing_candidate_on_flowbox hW_amb hV_f hW_neg hV_q'_open
      hV_f_sub hW_neg_sub hVq'_sub_Vf hg hT_kill hq0_Vq' hf_cd hf_stat hsub_neg
      hZ_kill hZ_comm hr_y1_pos hδ₁_pos hΨ0 hGq0 hG_cd hq_box_cd hΨG_box hΨG
      hL_all_cd hL_all_time hL_all_geod hΨ_s_deriv hf_strict_mono
  obtain ⟨W_loc, ω_skew, hW_loc_open, hq0_Wloc, hW_loc_sub_W1, hωs_cd, hωs_time,
      hωs_agree, hωs_skew, hωs_transport, htransport_zero⟩ :=
    exists_auxiliary_skew_twoForm_on_flowbox hW_amb hV_f hV_q'_open hW_loc1_open
      hV_f_sub hW_neg_sub hVq'_sub_Vf hW_loc1_sub_Vq' hg hT_kill hq0_Vq'
      hf_cd hf_stat hsub_neg hZ_kill hr_y1_pos hr_y_mid_pos hr_y_mid_le_y1
      hδ_ode1_pos hδ_ode1_lt hW_loc1_def hΨ0 hGq0 hG_cd hq_box_cd hΨG_box hΨG
      hL_all_cd hL_all_time hΨ_s_deriv hf_strict_mono hZ_ext1_cd hZ_ext1_time hZ_ext1_agree
  have hW_loc_sub_Vq' : W_loc ⊆ V_q' := hW_loc_sub_W1.trans hW_loc1_sub_Vq'
  have hsub_cyl1 : stationaryCylinder4 W_loc ⊆ stationaryCylinder4 W_loc1 :=
    stationaryCylinder4_mono hW_loc_sub_W1
  have hsub_cyl_Vq' : stationaryCylinder4 W_loc ⊆ stationaryCylinder4 V_q' :=
    stationaryCylinder4_mono hW_loc_sub_Vq'
  exact ⟨W_loc, L_all, Z_ext1, ω_skew, hW_loc_open, hq0_Wloc, hW_loc_sub_Vq'.trans hVq'_sub_Vf,
    fun μ => (hL_all_cd μ).mono hsub_cyl_Vq',
    fun μ => (hZ_ext1_cd μ).mono hsub_cyl1,
    hωs_cd,
    fun q _ t => hL_all_time q t,
    fun q hq t => hZ_ext1_time q (hW_loc_sub_W1 hq) t,
    hωs_time,
    fun x hx => hL_all_geod x (hsub_cyl_Vq' hx),
    fun x hx hfx => hZ_ext1_agree x (hsub_cyl1 hx) hfx,
    hωs_agree,
    hωs_skew,
    fun x hx μ => hZ_ext1_jacobi x (hsub_cyl1 hx) μ,
    hωs_transport,
    htransport_zero,
    hLf_pos⟩

/-! ### 2B. Tensorial `(0, k)` calculus, Lemma 2.2, Bianchi/wave identities, and closed wave–transport system -/

/-- Covariant `(0, k)` tensor field on `ℝ⁴` in global Cartesian coordinates. -/
abbrev Tensor04 (k : ℕ) : Type := Vec4 → (Fin k → Fin 4) → ℝ

/-- Covariant derivative `D V : Tensor04 (k + 1)` of a `(0, k)` tensor field `V`, with derivative
index in slot `0` and the `k` tensor indices in slots `1, …, k`. -/
def covDeriv04 (g : Sym2Field4) (k : ℕ) (V : Tensor04 k) : Tensor04 (k + 1) :=
  fun x idx =>
    let β := idx 0
    let α : Fin k → Fin 4 := fun j => idx j.succ
    pderiv4 β (fun y => V y α) x -
      ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) * V x (Function.update α j τ)

@[simp] lemma covDeriv04_cons (g : Sym2Field4) (k : ℕ) (V : Tensor04 k)
    (x : Vec4) (β : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k V x (Fin.cons β α) =
      pderiv4 β (fun y => V y α) x -
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) * V x (Function.update α j τ) := by
  unfold covDeriv04
  dsimp only
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Lie derivative `ℒ_X V : Tensor04 k` of a `(0, k)` tensor field `V` along `X`. -/
def lieDeriv04 (X : VecField4) (k : ℕ) (V : Tensor04 k) : Tensor04 k :=
  fun x α =>
    (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => V y α) x) +
    (∑ j : Fin k, ∑ ρ : Fin 4,
      pderiv4 (α j) (fun y => X y ρ) x * V x (Function.update α j ρ))

/-- Scalar covariant wave operator `□_g φ(x) = ∑_{μ, ν} g^{μν}(x) (∂_μ ∂_ν φ(x) - ∑_σ Γ^σ_{μν}(x) ∂_σ φ(x))`. -/
def waveOp4 (g : Sym2Field4) (φ : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (g x)⁻¹ μ ν *
      (pderiv4 μ (pderiv4 ν φ) x - ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ φ x)

/-- Lowered deformation-connection tensor
`Γ^{(X)}_{αβμ} = ½ (D_α π^{(X)}_{βμ} + D_β π^{(X)}_{αμ} - D_μ π^{(X)}_{αβ})`
of Ionescu–Klainerman (`J. Amer. Math. Soc.` 26 (2013), §2.1, Lemma 2.2), where
`π^{(X)} = ℒ_X g`. -/
def deformConnLow4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α β μ : Fin 4) : ℝ :=
  let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
  (1 / 2 : ℝ) *
    (covDeriv04 g 2 π0 x (Fin.cons α ![β, μ]) +
     covDeriv04 g 2 π0 x (Fin.cons β ![α, μ]) -
     covDeriv04 g 2 π0 x (Fin.cons μ ![α, β]))

/-- Raised deformation-connection tensor `Γ^{(X) ρ}_{αβ} = ∑_μ g^{ρμ} Γ^{(X)}_{αβμ}`. -/
def deformConnUp4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α β ρ : Fin 4) : ℝ :=
  ∑ μ : Fin 4, (g x)⁻¹ ρ μ * deformConnLow4 g X x α β μ

lemma contDiffOn_covDeriv04 {g : Sym2Field4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hU : IsOpen U)
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x a b) U)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V x α) U)
    (idx : Fin (k + 1) → Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDeriv04 g k V x idx) U := by
  unfold covDeriv04
  refine (contDiffOn_pderiv4_top (idx 0) hU (hV (fun j => idx j.succ))).sub ?_
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun τ _ =>
    (contDiffOn_christoffel4 hU hg hdet τ (idx 0) (idx j.succ)).mul
      (hV (Function.update (fun i => idx i.succ) j τ))

lemma contDiffOn_lieDeriv04 {X : VecField4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hU : IsOpen U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x μ) U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V x α) U)
    (α : Fin k → Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDeriv04 X k V x α) U := by
  unfold lieDeriv04
  refine (ContDiffOn.sum fun σ _ => (hX σ).mul (contDiffOn_pderiv4_top σ hU (hV α))).add ?_
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
    (contDiffOn_pderiv4_top (α j) hU (hX ρ)).mul (hV (Function.update α j ρ))

/-- General Kostant second-covariant-derivative identity (`IK 2013` eq. `(2.15)`):
for any `C²` vector field `X` on `(U, g)`,
`D_a D_b X_c = ∑_d R_{cbad} X^d + Γ^{(X)}_{abc}`. -/
lemma general_kostant_second_covDeriv4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    {x : Vec4} (hx : x ∈ U) (a b c : Fin 4) :
    covDeriv2Covec4 g X x a b c =
      (∑ d : Fin 4, riemannLow4 g x c b a d * X x d) + deformConnLow4 g X x a b c := by
  have hXb_cd2 : ∀ q : Fin 4, ContDiffOn ℝ 2 (fun y => covectorLower4 g X y q) U := by
    intro q; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => ((hg.smooth q μ).of_le (by simp)).mul (hX μ)
  have hF_cd1 : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun y => covDerivCovec4 g X y p q) U := by
    intro p q; unfold covDerivCovec4
    have hd1 : ContDiffOn ℝ 1 (pderiv4 p (fun y => covectorLower4 g X y q)) U := by
      intro z hz
      exact (contDiffAt_pderiv4 (n := 1) p
        ((hXb_cd2 q).contDiffAt (hg.open_domain.mem_nhds hz)) (by norm_num)).contDiffWithinAt
    refine hd1.sub (ContDiffOn.sum fun σ _ => ?_)
    have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
    exact ((contDiffOn_christoffel4 hg.open_domain hg.smooth hdet σ p q).of_le (by simp)).mul
      ((hXb_cd2 σ).of_le one_le_two)
  have hric : ∀ m p q : Fin 4,
      covDeriv2Covec4 g X x m p q - covDeriv2Covec4 g X x p m q =
        -∑ s : Fin 4, riemannLow4 g x s q m p * X x s := by
    intro m p q
    have hc := covDeriv_comm_covec4 hg hXb_cd2 hx m p q
    change covDeriv2Covec4 g X x m p q - covDeriv2Covec4 g X x p m q = _ at hc
    rw [hc]
    unfold riemannLow4 covectorLower4
    have hgs : ∀ j k : Fin 4, g x j k = g x k j := fun j k => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm k) j
      simpa [Matrix.transpose_apply] using this
    simp only [Fin.sum_univ_four]
    simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring
  let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
  have hDπ_eq : ∀ u p q : Fin 4,
      covDeriv04 g 2 π0 x (Fin.cons u ![p, q]) =
        covDeriv2Covec4 g X x u p q + covDeriv2Covec4 g X x u q p := by
    intro u p q
    rw [covDeriv04_cons]
    have hev : (fun y => π0 y ![p, q]) =ᶠ[nhds x]
        (fun y => covDerivCovec4 g X y p q + covDerivCovec4 g X y q p) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with y hy
      exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun μ => (hX μ).of_le one_le_two) hy p q).symm
    have hF_diff : ∀ r s : Fin 4, DifferentiableAt ℝ (fun y => covDerivCovec4 g X y r s) x :=
      fun r s => ((hF_cd1 r s).contDiffAt (hg.open_domain.mem_nhds hx)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_add (hF_diff p q) (hF_diff q p) u]
    have hπ_at : ∀ r s : Fin 4, π0 x ![r, s] =
        covDerivCovec4 g X x r s + covDerivCovec4 g X x s r :=
      fun r s => (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun μ => (hX μ).of_le one_le_two) hx r s).symm
    rw [Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update ![p, q] 0 τ = ![τ, q] := by
      intro τ; ext j; fin_cases j <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update ![p, q] 1 τ = ![p, τ] := by
      intro τ; ext j; fin_cases j <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, hπ_at]
    unfold covDeriv2Covec4
    simp only [Fin.sum_univ_four]; ring
  have h1 := hric a b c
  have h2 := hric b c a
  have h3 := hric c a b
  have hp_abc := hDπ_eq a b c
  have hp_bac := hDπ_eq b a c
  have hp_cab := hDπ_eq c a b
  have hpt : ∀ d : Fin 4,
      -riemannLow4 g x d c a b + riemannLow4 g x d a b c - riemannLow4 g x d b c a =
        2 * riemannLow4 g x c b a d := by
    intro d
    have hb := riemannLow4_bianchi1 hg hx d c a b
    have hp := riemannLow4_pair_symm hg hx d a b c
    have hs1 := riemannLow4_skew12 hg hx b c d a
    have hs2 := riemannLow4_skew34 g x c b d a
    linarith
  have hsum_R :
      (-∑ d : Fin 4, riemannLow4 g x d c a b * X x d) -
      (-∑ d : Fin 4, riemannLow4 g x d a b c * X x d) +
      (-∑ d : Fin 4, riemannLow4 g x d b c a * X x d) =
      2 * ∑ d : Fin 4, riemannLow4 g x c b a d * X x d := by
    calc
      (-∑ d : Fin 4, riemannLow4 g x d c a b * X x d) -
          (-∑ d : Fin 4, riemannLow4 g x d a b c * X x d) +
          (-∑ d : Fin 4, riemannLow4 g x d b c a * X x d)
        = ∑ d : Fin 4, (-riemannLow4 g x d c a b + riemannLow4 g x d a b c -
            riemannLow4 g x d b c a) * X x d := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ d : Fin 4, (2 * riemannLow4 g x c b a d) * X x d :=
            Finset.sum_congr rfl fun d _ => by rw [hpt d]
      _ = 2 * ∑ d : Fin 4, riemannLow4 g x c b a d * X x d := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  unfold deformConnLow4
  dsimp only
  linarith

/-- Coordinate Lie variation `(ℒ_X Γ)^ρ_{β a}` of the Christoffel symbols along `X`. -/
private def deltaChristoffel4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (ρ β a : Fin 4) : ℝ :=
  pderiv4 β (pderiv4 a (fun y => X y ρ)) x +
  ∑ σ : Fin 4,
    (X x σ * pderiv4 σ (fun y => christoffel4 g y ρ β a) x -
     pderiv4 σ (fun y => X y ρ) x * christoffel4 g x σ β a +
     pderiv4 β (fun y => X y σ) x * christoffel4 g x ρ σ a +
     pderiv4 a (fun y => X y σ) x * christoffel4 g x ρ β σ)

/-- Double-sum `i ≠ j` cancellation helper for `(0, k)` tensor commutators. -/
private lemma sum_off_diag_antisymm_zero {k : ℕ}
    (F : Fin k → Fin k → ℝ)
    (hskew : ∀ j i : Fin k, i ≠ j → F j i + F i j = 0) :
    ∑ j : Fin k, ∑ i ∈ univ.erase j, F j i = 0 := by
  have her : ∀ (a : Fin k) (G : Fin k → ℝ),
      ∑ b ∈ univ.erase a, G b = ∑ b : Fin k, if b = a then 0 else G b := by
    intro a G
    rw [← Finset.add_sum_erase univ (fun b => if b = a then 0 else G b) (Finset.mem_univ a)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ a := Finset.ne_of_mem_erase hb
    simp [hne]
  have h1 : ∑ j : Fin k, ∑ i ∈ univ.erase j, F j i =
      ∑ i : Fin k, ∑ j ∈ univ.erase i, F j i := by
    simp_rw [her]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h; simp [h, h']
  have h2 : (∑ j : Fin k, ∑ i ∈ univ.erase j, F j i) +
      (∑ j : Fin k, ∑ i ∈ univ.erase j, F j i) = 0 := by
    conv_lhs => enter [2]; rw [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact hskew j i (Finset.ne_of_mem_erase hi)
  linarith

/-- Pure coordinate commutator `(D_β (ℒ_X V) - ℒ_X (D_β V))(x, α)` for any `C²` `(0, k)` tensor `V`. -/
private lemma covDeriv04_lieDeriv04_sub_eq_deltaChristoffel
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 2 (fun x => V x α) U)
    {x : Vec4} (hx : x ∈ U) (β : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (lieDeriv04 X k V) x (Fin.cons β α) -
      lieDeriv04 X (k + 1) (covDeriv04 g k V) x (Fin.cons β α) =
      ∑ j : Fin k, ∑ ρ : Fin 4,
        deltaChristoffel4 g X x ρ β (α j) * V x (Function.update α j ρ) := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hX2 : ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun z => X z μ) x :=
    fun μ => (hX μ).contDiffAt (hU.mem_nhds hx)
  have hX1 : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => X z μ) x :=
    fun μ => ((hX2 μ).of_le one_le_two).differentiableAt one_ne_zero
  have hdX1 : ∀ a μ : Fin 4, DifferentiableAt ℝ (pderiv4 a (fun z => X z μ)) x :=
    fun a μ => (contDiffAt_pderiv4 (n := 1) a (hX2 μ) (by norm_num)).differentiableAt one_ne_zero
  have hV2 : ∀ γ : Fin k → Fin 4, ContDiffAt ℝ 2 (fun z => V z γ) x :=
    fun γ => (hV γ).contDiffAt (hU.mem_nhds hx)
  have hV1 : ∀ γ : Fin k → Fin 4, DifferentiableAt ℝ (fun z => V z γ) x :=
    fun γ => ((hV2 γ).of_le one_le_two).differentiableAt one_ne_zero
  have hdV1 : ∀ a : Fin 4, ∀ γ : Fin k → Fin 4,
      DifferentiableAt ℝ (pderiv4 a (fun z => V z γ)) x :=
    fun a γ => (contDiffAt_pderiv4 (n := 1) a (hV2 γ) (by norm_num)).differentiableAt one_ne_zero
  have hc_diff : ∀ τ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z τ a b) x :=
    fun τ a b => (((contDiffOn_christoffel4 hU hg.smooth hdet τ a b).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hd_LV : pderiv4 β (fun y => lieDeriv04 X k V y α) x =
      (∑ σ : Fin 4, (pderiv4 β (fun y => X y σ) x * pderiv4 σ (fun y => V y α) x +
        X x σ * pderiv4 β (pderiv4 σ (fun y => V y α)) x)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (pderiv4 β (pderiv4 (α j) (fun y => X y ρ)) x * V x (Function.update α j ρ) +
         pderiv4 (α j) (fun y => X y ρ) x *
           pderiv4 β (fun y => V y (Function.update α j ρ)) x)) := by
    unfold lieDeriv04
    have hd1 : DifferentiableAt ℝ
        (fun y => ∑ σ : Fin 4, X y σ * pderiv4 σ (fun z => V z α) y) x :=
      DifferentiableAt.fun_sum fun σ _ => (hX1 σ).mul (hdV1 σ α)
    have hd2 : DifferentiableAt ℝ
        (fun y => ∑ j : Fin k, ∑ ρ : Fin 4,
          pderiv4 (α j) (fun z => X z ρ) y * V y (Function.update α j ρ)) x :=
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun ρ _ =>
        (hdX1 (α j) ρ).mul (hV1 _)
    rw [pderiv4_add hd1 hd2 β,
        pderiv4_sum univ (fun σ _ => (hX1 σ).fun_mul (hdV1 σ α)) β,
        pderiv4_sum univ (fun j _ => DifferentiableAt.fun_sum fun ρ _ =>
          (hdX1 (α j) ρ).fun_mul (hV1 _)) β]
    congr 1
    · exact Finset.sum_congr rfl fun σ _ => pderiv4_mul (hX1 σ) (hdV1 σ α) β
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv4_sum univ (fun ρ _ => (hdX1 (α j) ρ).fun_mul (hV1 _)) β]
      exact Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hdX1 (α j) ρ) (hV1 _) β
  have hd_DV : ∀ σ : Fin 4,
      pderiv4 σ (fun y => covDeriv04 g k V y (Fin.cons β α)) x =
        pderiv4 σ (pderiv4 β (fun y => V y α)) x -
        ∑ j : Fin k, ∑ τ : Fin 4,
          (pderiv4 σ (fun y => christoffel4 g y τ β (α j)) x * V x (Function.update α j τ) +
           christoffel4 g x τ β (α j) *
             pderiv4 σ (fun y => V y (Function.update α j τ)) x) := by
    intro σ
    simp only [covDeriv04_cons]
    have hd2 : DifferentiableAt ℝ
        (fun y => ∑ j : Fin k, ∑ τ : Fin 4,
          christoffel4 g y τ β (α j) * V y (Function.update α j τ)) x :=
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun τ _ =>
        (hc_diff τ β (α j)).mul (hV1 _)
    rw [pderiv4_sub (hdV1 β α) hd2 σ,
        pderiv4_sum univ (fun j _ => DifferentiableAt.fun_sum fun τ _ =>
          (hc_diff τ β (α j)).fun_mul (hV1 _)) σ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv4_sum univ (fun τ _ => (hc_diff τ β (α j)).fun_mul (hV1 _)) σ]
    exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hc_diff τ β (α j)) (hV1 _) σ
  have hL_DV : lieDeriv04 X (k + 1) (covDeriv04 g k V) x (Fin.cons β α) =
      (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => covDeriv04 g k V y (Fin.cons β α)) x) +
      (∑ ρ : Fin 4, pderiv4 β (fun y => X y ρ) x * covDeriv04 g k V x (Fin.cons ρ α)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        pderiv4 (α j) (fun y => X y ρ) x *
          covDeriv04 g k V x (Fin.cons β (Function.update α j ρ))) := by
    unfold lieDeriv04
    conv_lhs => arg 2; rw [Fin.sum_univ_succ]
    have hu0 : ∀ ρ : Fin 4, Function.update (Fin.cons β α) 0 ρ = (Fin.cons ρ α : Fin (k + 1) → Fin 4) := by
      intro ρ; ext m; refine Fin.cases ?_ ?_ m <;> simp
    have hus : ∀ (j : Fin k) (ρ : Fin 4),
        Function.update (Fin.cons β α : Fin (k + 1) → Fin 4) j.succ ρ =
          (Fin.cons β (Function.update α j ρ) : Fin (k + 1) → Fin 4) := by
      intro j ρ; ext m; refine Fin.cases ?_ ?_ m
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
      · intro i; by_cases hij : i = j
        · subst hij; simp
        · have hs : i.succ ≠ j.succ := (Fin.succ_inj.not.mpr hij)
          simp [hij, hs]
    simp_rw [Fin.cons_zero, Fin.cons_succ, hu0, hus]
    ring
  rw [covDeriv04_cons, hL_DV, hd_LV]
  simp_rw [hd_DV, covDeriv04_cons]
  unfold lieDeriv04
  have hcomm_V : ∀ σ : Fin 4,
      pderiv4 β (pderiv4 σ (fun y => V y α)) x = pderiv4 σ (pderiv4 β (fun y => V y α)) x :=
    fun σ => pderiv4_comm β σ (hV2 α)
  simp_rw [hcomm_V]
  let D_ij : Fin k → Fin k → ℝ := fun j i =>
    (∑ ρ : Fin 4, ∑ τ : Fin 4,
      pderiv4 (α j) (fun y => X y ρ) x *
        christoffel4 g x τ β (Function.update α j ρ i) *
        V x (Function.update (Function.update α j ρ) i τ)) -
    (∑ τ : Fin 4, ∑ ρ : Fin 4,
      christoffel4 g x τ β (α j) *
        pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
        V x (Function.update (Function.update α j τ) i ρ))
  have hsplit_ij :
      (∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
        (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
          V x (Function.update (Function.update α j ρ) i τ))) -
      (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
        (∑ i : Fin k, ∑ ρ : Fin 4, pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
          V x (Function.update (Function.update α j τ) i ρ))) =
      ∑ j : Fin k, D_ij j j := by
    have hsum_D :
        (∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
            V x (Function.update (Function.update α j ρ) i τ))) -
        (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
          (∑ i : Fin k, ∑ ρ : Fin 4, pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
            V x (Function.update (Function.update α j τ) i ρ))) =
        ∑ j : Fin k, ∑ i : Fin k, D_ij j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [D_ij]; rw [Finset.sum_sub_distrib]
      congr 1 <;> (simp_rw [Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm])
    rw [hsum_D]
    have hdiag_split : ∑ j : Fin k, ∑ i : Fin k, D_ij j i =
        (∑ j : Fin k, D_ij j j) + ∑ j : Fin k, ∑ i ∈ univ.erase j, D_ij j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hdiag_split]
    have hoff : ∑ j : Fin k, ∑ i ∈ univ.erase j, D_ij j i = 0 := by
      refine sum_off_diag_antisymm_zero D_ij fun j i hij => ?_
      have hji : j ≠ i := Ne.symm hij
      dsimp [D_ij]
      simp_rw [Function.update_of_ne hij, Function.update_of_ne hji]
      have hswap1 : (∑ ρ : Fin 4, ∑ τ : Fin 4,
          pderiv4 (α j) (fun y => X y ρ) x * christoffel4 g x τ β (α i) *
            V x (Function.update (Function.update α j ρ) i τ)) =
          ∑ τ : Fin 4, ∑ ρ : Fin 4,
            christoffel4 g x τ β (α i) * pderiv4 (α j) (fun y => X y ρ) x *
              V x (Function.update (Function.update α i τ) j ρ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [Function.update_comm hji ρ τ α]; ring
      have hswap2 : (∑ ρ : Fin 4, ∑ τ : Fin 4,
          pderiv4 (α i) (fun y => X y ρ) x * christoffel4 g x τ β (α j) *
            V x (Function.update (Function.update α i ρ) j τ)) =
          ∑ τ : Fin 4, ∑ ρ : Fin 4,
            christoffel4 g x τ β (α j) * pderiv4 (α i) (fun y => X y ρ) x *
              V x (Function.update (Function.update α j τ) i ρ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [Function.update_comm hij ρ τ α]; ring
      rw [hswap1, hswap2]; ring
    rw [hoff, add_zero]
  have hD_diag : ∀ j : Fin k, D_ij j j =
      ∑ ρ : Fin 4,
        (∑ σ : Fin 4, (pderiv4 (α j) (fun y => X y σ) x * christoffel4 g x ρ β σ -
          pderiv4 σ (fun y => X y ρ) x * christoffel4 g x σ β (α j))) *
        V x (Function.update α j ρ) := by
    intro j; dsimp [D_ij]
    simp_rw [Function.update_self, Function.update_idem]
    have h1 : (∑ ρ : Fin 4, ∑ τ : Fin 4,
        pderiv4 (α j) (fun y => X y ρ) x * christoffel4 g x τ β ρ *
          V x (Function.update α j τ)) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (pderiv4 (α j) (fun y => X y σ) x * christoffel4 g x ρ β σ) *
            V x (Function.update α j ρ) := Finset.sum_comm
    rw [h1]
    have h2 : (∑ τ : Fin 4, ∑ ρ : Fin 4,
        christoffel4 g x τ β (α j) * pderiv4 τ (fun y => X y ρ) x *
          V x (Function.update α j ρ)) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (pderiv4 σ (fun y => X y ρ) x * christoffel4 g x σ β (α j)) *
            V x (Function.update α j ρ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (sub_mul _ _ _).symm
  have hcancel_V :
      ((∑ σ : Fin 4, (pderiv4 β (fun y => X y σ) x * pderiv4 σ (fun y => V y α) x +
          X x σ * pderiv4 σ (pderiv4 β (fun y => V y α)) x)) +
        (∑ j : Fin k, ∑ ρ : Fin 4,
          (pderiv4 β (pderiv4 (α j) (fun y => X y ρ)) x * V x (Function.update α j ρ) +
           pderiv4 (α j) (fun y => X y ρ) x *
             pderiv4 β (fun y => V y (Function.update α j ρ)) x)) -
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
          ((∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => V y (Function.update α j τ)) x) +
           (∑ i : Fin k, ∑ ρ : Fin 4,
             pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
               V x (Function.update (Function.update α j τ) i ρ)))) -
      ((∑ σ : Fin 4, X x σ *
          (pderiv4 σ (pderiv4 β (fun y => V y α)) x -
           ∑ j : Fin k, ∑ τ : Fin 4,
             (pderiv4 σ (fun y => christoffel4 g y τ β (α j)) x * V x (Function.update α j τ) +
              christoffel4 g x τ β (α j) *
                pderiv4 σ (fun y => V y (Function.update α j τ)) x))) +
        (∑ ρ : Fin 4, pderiv4 β (fun y => X y ρ) x *
          (pderiv4 ρ (fun y => V y α) x -
           ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ ρ (α j) * V x (Function.update α j τ))) +
        (∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
          (pderiv4 β (fun y => V y (Function.update α j ρ)) x -
           ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
             V x (Function.update (Function.update α j ρ) i τ)))) =
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (pderiv4 β (pderiv4 (α j) (fun y => X y ρ)) x +
         ∑ σ : Fin 4,
           (X x σ * pderiv4 σ (fun y => christoffel4 g y ρ β (α j)) x +
            pderiv4 β (fun y => X y σ) x * christoffel4 g x ρ σ (α j))) *
        V x (Function.update α j ρ)) +
      ((∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
            V x (Function.update (Function.update α j ρ) i τ))) -
       (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
          (∑ i : Fin k, ∑ ρ : Fin 4, pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
            V x (Function.update (Function.update α j τ) i ρ)))) := by
    simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hXΓ : (∑ j : Fin k, ∑ τ : Fin 4, ∑ σ : Fin 4,
        christoffel4 g x τ β (α j) *
          (X x σ * pderiv4 σ (fun y => V y (Function.update α j τ)) x)) =
        ∑ σ : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
          X x σ * (christoffel4 g x τ β (α j) *
            pderiv4 σ (fun y => V y (Function.update α j τ)) x) := by
      trans (∑ j : Fin k, ∑ σ : Fin 4, ∑ τ : Fin 4,
        X x σ * (christoffel4 g x τ β (α j) *
          pderiv4 σ (fun y => V y (Function.update α j τ)) x))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      · exact Finset.sum_comm
    have hXdΓ : (∑ σ : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        X x σ * (pderiv4 σ (fun y => christoffel4 g y ρ β (α j)) x *
          V x (Function.update α j ρ))) =
        ∑ j : Fin k, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          X x σ * pderiv4 σ (fun y => christoffel4 g y ρ β (α j)) x *
            V x (Function.update α j ρ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    have hdXΓ : (∑ σ : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        pderiv4 β (fun y => X y σ) x *
          (christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ))) =
        ∑ j : Fin k, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          pderiv4 β (fun y => X y σ) x * christoffel4 g x ρ σ (α j) *
            V x (Function.update α j ρ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [mul_add, Finset.mul_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [hXΓ, hXdΓ, hdXΓ]; ring
  rw [hcancel_V, hsplit_ij]
  simp_rw [hD_diag]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  unfold deltaChristoffel4
  simp only [Fin.sum_univ_four]; ring

/-- Identification `deltaChristoffel4 g X x ρ β a = deformConnUp4 g X x a β ρ` by evaluating
`covDeriv04_lieDeriv04_sub_eq_deltaChristoffel` on `V = g` (`k = 2`, `D g = 0`). -/
private lemma deltaChristoffel4_eq_deformConnUp4
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    {x : Vec4} (hx : x ∈ U) (ρ β a : Fin 4) :
    deltaChristoffel4 g X x ρ β a = deformConnUp4 g X x a β ρ := by
  let G2 : Tensor04 2 := fun y idx => g y (idx 0) (idx 1)
  have hG2_cd : ∀ α : Fin 2 → Fin 4, ContDiffOn ℝ 2 (fun y => G2 y α) U :=
    fun α => (hg.smooth (α 0) (α 1)).of_le (by simp)
  have hDG2_zero : ∀ y ∈ U, ∀ idx : Fin 3 → Fin 4, covDeriv04 g 2 G2 y idx = 0 := by
    intro y hy idx
    have hcons : idx = Fin.cons (idx 0) ![idx 1, idx 2] := by ext i; fin_cases i <;> rfl
    rw [hcons, covDeriv04_cons]
    have hg_fn : (fun z => G2 z ![idx 1, idx 2]) = (fun z => g z (idx 1) (idx 2)) := rfl
    rw [hg_fn, pderiv4_metric_eq_christoffel_sum hg hy (idx 0) (idx 1) (idx 2), Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, G2 y (Function.update ![idx 1, idx 2] 0 τ) = g y τ (idx 2) := by
      intro τ; dsimp [G2]; simp
    have hu1 : ∀ τ : Fin 4, G2 y (Function.update ![idx 1, idx 2] 1 τ) = g y (idx 1) τ := by
      intro τ; dsimp [G2]; simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]; rw [Finset.sum_add_distrib]; ring
  have hLG2_eq : ∀ y : Vec4, ∀ p q : Fin 4,
      lieDeriv04 X 2 G2 y ![p, q] = lieDerivMetric4 X g y p q := by
    intro y p q
    unfold lieDeriv04 lieDerivMetric4 G2
    rw [Fin.sum_univ_two]
    have hu0 : ∀ r : Fin 4, Function.update ![p, q] 0 r = ![r, q] := by
      intro r; ext j; fin_cases j <;> simp
    have hu1 : ∀ r : Fin 4, Function.update ![p, q] 1 r = ![p, r] := by
      intro r; ext j; fin_cases j <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_four]; ring
  let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
  have hDπ_delta : ∀ u p q : Fin 4,
      covDeriv04 g 2 π0 x (Fin.cons u ![p, q]) =
        ∑ σ : Fin 4, (deltaChristoffel4 g X x σ u p * g x σ q +
          deltaChristoffel4 g X x σ u q * g x p σ) := by
    intro u p q
    have hid := covDeriv04_lieDeriv04_sub_eq_deltaChristoffel hg hX hG2_cd hx u ![p, q]
    have hL0 : lieDeriv04 X 3 (covDeriv04 g 2 G2) x (Fin.cons u ![p, q]) = 0 := by
      unfold lieDeriv04
      have hp0 : ∀ σ : Fin 4,
          pderiv4 σ (fun y => covDeriv04 g 2 G2 y (Fin.cons u ![p, q])) x = 0 := by
        intro σ
        have hev : (fun y => covDeriv04 g 2 G2 y (Fin.cons u ![p, q])) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [hg.open_domain.mem_nhds hx] with y hy
          exact hDG2_zero y hy _
        rw [pderiv4_eq_of_eventuallyEq hev σ, pderiv4_const]
      simp_rw [hp0, hDG2_zero x hx]; simp
    have hD_eq : covDeriv04 g 2 (lieDeriv04 X 2 G2) x (Fin.cons u ![p, q]) =
        covDeriv04 g 2 π0 x (Fin.cons u ![p, q]) := by
      rw [covDeriv04_cons, covDeriv04_cons]
      have hfn : (fun y => lieDeriv04 X 2 G2 y ![p, q]) = (fun y => π0 y ![p, q]) :=
        funext fun y => hLG2_eq y p q
      rw [hfn]; congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
      dsimp [π0]
      have h2eq : Function.update ![p, q] j τ =
          ![Function.update ![p, q] j τ 0, Function.update ![p, q] j τ 1] := by
        ext i; fin_cases i <;> rfl
      conv_lhs => rw [h2eq]
      rw [hLG2_eq]
    rw [hL0, sub_zero, hD_eq] at hid
    rw [hid, Fin.sum_univ_two]
    have hu0 : ∀ σ : Fin 4, Function.update ![p, q] 0 σ = ![σ, q] := by
      intro σ; ext j; fin_cases j <;> simp
    have hu1 : ∀ σ : Fin 4, Function.update ![p, q] 1 σ = ![p, σ] := by
      intro σ; ext j; fin_cases j <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    dsimp [G2]; rw [← Finset.sum_add_distrib]
  have hdelta_symm : ∀ σ u v : Fin 4,
      deltaChristoffel4 g X x σ u v = deltaChristoffel4 g X x σ v u := by
    intro σ u v; unfold deltaChristoffel4
    have hX2_at : ContDiffAt ℝ 2 (fun y => X y σ) x :=
      (hX σ).contDiffAt (hg.open_domain.mem_nhds hx)
    rw [pderiv4_comm u v hX2_at]; congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hev_c : (fun y => christoffel4 g y σ u v) =ᶠ[nhds x]
        (fun y => christoffel4 g y σ v u) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with y hy
      exact christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hy σ u v
    rw [pderiv4_eq_of_eventuallyEq hev_c τ,
        christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx τ u v]
    have hc1 : christoffel4 g x σ τ v = christoffel4 g x σ v τ :=
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ τ v
    have hc2 : christoffel4 g x σ u τ = christoffel4 g x σ τ u :=
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ u τ
    rw [hc1, hc2]; ring
  have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
    simpa [Matrix.transpose_apply] using this
  have hlow_eq : ∀ μ : Fin 4,
      deformConnLow4 g X x a β μ = ∑ σ : Fin 4, deltaChristoffel4 g X x σ β a * g x σ μ := by
    intro μ; unfold deformConnLow4; dsimp only
    rw [hDπ_delta a β μ, hDπ_delta β a μ, hDπ_delta μ a β]
    have hcomb :
        (∑ σ : Fin 4, (deltaChristoffel4 g X x σ a β * g x σ μ +
          deltaChristoffel4 g X x σ a μ * g x β σ)) +
        (∑ σ : Fin 4, (deltaChristoffel4 g X x σ β a * g x σ μ +
          deltaChristoffel4 g X x σ β μ * g x a σ)) -
        (∑ σ : Fin 4, (deltaChristoffel4 g X x σ μ a * g x σ β +
          deltaChristoffel4 g X x σ μ β * g x a σ)) =
        ∑ σ : Fin 4, 2 * (deltaChristoffel4 g X x σ β a * g x σ μ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hdelta_symm σ a β, hdelta_symm σ a μ, hdelta_symm σ β μ, hgs β σ]
      ring
    rw [hcomb, ← Finset.mul_sum]; ring
  unfold deformConnUp4
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hGinv : ∀ σ : Fin 4, (∑ μ : Fin 4, (g x)⁻¹ ρ μ * g x σ μ) = if ρ = σ then 1 else 0 := by
    intro σ
    have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x) hu) σ) ρ
    have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
      have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
      simpa [Matrix.transpose_apply] using this
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    calc
      ∑ μ : Fin 4, (g x)⁻¹ ρ μ * g x σ μ
        = ∑ μ : Fin 4, g x σ μ * (g x)⁻¹ μ ρ :=
            Finset.sum_congr rfl fun μ _ => by rw [his ρ μ, mul_comm]
      _ = if σ = ρ then 1 else 0 := hmul
      _ = if ρ = σ then 1 else 0 := by
          by_cases h : ρ = σ
          · subst h; simp
          · have h' : σ ≠ ρ := Ne.symm h; simp [h, h']
  symm
  calc
    ∑ μ : Fin 4, (g x)⁻¹ ρ μ * deformConnLow4 g X x a β μ
      = ∑ μ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ ρ μ * (deltaChristoffel4 g X x σ β a * g x σ μ) :=
          Finset.sum_congr rfl fun μ _ => by rw [hlow_eq μ, Finset.mul_sum]
    _ = ∑ σ : Fin 4, deltaChristoffel4 g X x σ β a *
          (∑ μ : Fin 4, (g x)⁻¹ ρ μ * g x σ μ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
    _ = deltaChristoffel4 g X x ρ β a := by simp_rw [hGinv]; simp

/-- **Ionescu–Klainerman Lemma 2.2** (`J. Amer. Math. Soc.` 26 (2013), eq. `(2.5)`):
for any `C²` covariant `(0, k)` tensor field `V` and `C²` vector field `X` on `(U, g)`,
`D_β (ℒ_X V)_{α_1 … α_k} - ℒ_X (D_β V)_{α_1 … α_k} = ∑_{j=1}^k ∑_ρ Γ^{(X) ρ}_{α_j β} V_{α[j ↦ ρ]}`. -/
theorem covDeriv04_lieDeriv04_comm
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 2 (fun x => V x α) U)
    {x : Vec4} (hx : x ∈ U) (β : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (lieDeriv04 X k V) x (Fin.cons β α) -
      lieDeriv04 X (k + 1) (covDeriv04 g k V) x (Fin.cons β α) =
      ∑ j : Fin k, ∑ ρ : Fin 4,
        deformConnUp4 g X x (α j) β ρ * V x (Function.update α j ρ) := by
  rw [covDeriv04_lieDeriv04_sub_eq_deltaChristoffel hg hX hV hx β α]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => by
    rw [deltaChristoffel4_eq_deformConnUp4 hg hX hx ρ β (α j)]

/-- General `(0, k)` Ricci commutator:
`(D_m D_n - D_n D_m) V_{α_1 … α_k} = - ∑_{j=1}^k ∑_τ R^τ_{α_j m n} V_{α[j ↦ τ]}`. -/
theorem covDeriv04_comm
    {g : Sym2Field4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 2 (fun x => V x α) U)
    {x : Vec4} (hx : x ∈ U) (m n : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g (k + 1) (covDeriv04 g k V) x (Fin.cons m (Fin.cons n α)) -
      covDeriv04 g (k + 1) (covDeriv04 g k V) x (Fin.cons n (Fin.cons m α)) =
      -∑ j : Fin k, ∑ τ : Fin 4,
        riemann4 g x τ (α j) m n * V x (Function.update α j τ) := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hV2 : ∀ γ : Fin k → Fin 4, ContDiffAt ℝ 2 (fun z => V z γ) x :=
    fun γ => (hV γ).contDiffAt (hU.mem_nhds hx)
  have hV1 : ∀ γ : Fin k → Fin 4, DifferentiableAt ℝ (fun z => V z γ) x :=
    fun γ => ((hV2 γ).of_le one_le_two).differentiableAt one_ne_zero
  have hdV1 : ∀ a : Fin 4, ∀ γ : Fin k → Fin 4,
      DifferentiableAt ℝ (pderiv4 a (fun z => V z γ)) x :=
    fun a γ => (contDiffAt_pderiv4 (n := 1) a (hV2 γ) (by norm_num)).differentiableAt one_ne_zero
  have hc_diff : ∀ τ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z τ a b) x :=
    fun τ a b => (((contDiffOn_christoffel4 hU hg.smooth hdet τ a b).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hexp_DD : ∀ u v : Fin 4,
      covDeriv04 g (k + 1) (covDeriv04 g k V) x (Fin.cons u (Fin.cons v α)) =
        pderiv4 u (pderiv4 v (fun y => V y α)) x -
        (∑ j : Fin k, ∑ τ : Fin 4,
          (pderiv4 u (fun y => christoffel4 g y τ v (α j)) x * V x (Function.update α j τ) +
           christoffel4 g x τ v (α j) * pderiv4 u (fun y => V y (Function.update α j τ)) x)) -
        (∑ τ : Fin 4, christoffel4 g x τ u v * covDeriv04 g k V x (Fin.cons τ α)) -
        (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ u (α j) *
          (pderiv4 v (fun y => V y (Function.update α j σ)) x -
           ∑ i : Fin k, ∑ τ : Fin 4,
             christoffel4 g x τ v (Function.update α j σ i) *
               V x (Function.update (Function.update α j σ) i τ))) := by
    intro u v
    rw [covDeriv04_cons, Fin.sum_univ_succ]
    have hu0 : ∀ τ : Fin 4, Function.update (Fin.cons v α) 0 τ = (Fin.cons τ α : Fin (k + 1) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hus : ∀ (j : Fin k) (σ : Fin 4),
        Function.update (Fin.cons v α : Fin (k + 1) → Fin 4) j.succ σ =
          (Fin.cons v (Function.update α j σ) : Fin (k + 1) → Fin 4) := by
      intro j σ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
      · intro i; by_cases hij : i = j
        · subst hij; simp
        · have hs : i.succ ≠ j.succ := (Fin.succ_inj.not.mpr hij)
          simp [hij, hs]
    simp_rw [Fin.cons_zero, Fin.cons_succ, hu0, hus]
    have hd_inner :
        pderiv4 u (fun y => covDeriv04 g k V y (Fin.cons v α)) x =
          pderiv4 u (pderiv4 v (fun y => V y α)) x -
          ∑ j : Fin k, ∑ τ : Fin 4,
            (pderiv4 u (fun y => christoffel4 g y τ v (α j)) x * V x (Function.update α j τ) +
             christoffel4 g x τ v (α j) * pderiv4 u (fun y => V y (Function.update α j τ)) x) := by
      simp only [covDeriv04_cons]
      have hd2 : DifferentiableAt ℝ
          (fun y => ∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g y τ v (α j) * V y (Function.update α j τ)) x :=
        DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun τ _ =>
          (hc_diff τ v (α j)).mul (hV1 _)
      rw [pderiv4_sub (hdV1 v α) hd2 u,
          pderiv4_sum univ (fun j _ => DifferentiableAt.fun_sum fun τ _ =>
            (hc_diff τ v (α j)).fun_mul (hV1 _)) u]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv4_sum univ (fun τ _ => (hc_diff τ v (α j)).fun_mul (hV1 _)) u]
      exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hc_diff τ v (α j)) (hV1 _) u
    rw [hd_inner]; simp_rw [covDeriv04_cons]; ring
  rw [hexp_DD m n, hexp_DD n m, pderiv4_comm m n (hV2 α)]
  have hcs_mn : ∀ τ : Fin 4, christoffel4 g x τ n m = christoffel4 g x τ m n := fun τ =>
    christoffel4_symm_on hU (fun z hz => (hg.lorentzian z hz).symm) hx τ n m
  simp_rw [hcs_mn]
  let Q_ij : Fin k → Fin k → ℝ := fun j i =>
    (∑ σ : Fin 4, ∑ τ : Fin 4,
      christoffel4 g x σ m (α j) * christoffel4 g x τ n (Function.update α j σ i) *
        V x (Function.update (Function.update α j σ) i τ)) -
    (∑ σ : Fin 4, ∑ τ : Fin 4,
      christoffel4 g x σ n (α j) * christoffel4 g x τ m (Function.update α j σ i) *
        V x (Function.update (Function.update α j σ) i τ))
  have hQ_off :
      (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
        (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
          V x (Function.update (Function.update α j σ) i τ))) -
      (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
        (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
          V x (Function.update (Function.update α j σ) i τ))) =
      ∑ j : Fin k, Q_ij j j := by
    have h1 :
        (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ))) -
        (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ))) =
        ∑ j : Fin k, ∑ i : Fin k, Q_ij j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [Q_ij]; rw [Finset.sum_sub_distrib]
      congr 1 <;> (simp_rw [Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm])
    rw [h1]
    have hdiag : ∑ j : Fin k, ∑ i : Fin k, Q_ij j i =
        (∑ j : Fin k, Q_ij j j) + ∑ j : Fin k, ∑ i ∈ univ.erase j, Q_ij j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hdiag]
    have hoff : ∑ j : Fin k, ∑ i ∈ univ.erase j, Q_ij j i = 0 := by
      refine sum_off_diag_antisymm_zero Q_ij fun j i hij => ?_
      have hji : j ≠ i := Ne.symm hij
      dsimp [Q_ij]
      simp_rw [Function.update_of_ne hij, Function.update_of_ne hji]
      have hswap1 : (∑ σ : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x σ m (α j) * christoffel4 g x τ n (α i) *
            V x (Function.update (Function.update α j σ) i τ)) =
          ∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x σ n (α i) * christoffel4 g x τ m (α j) *
              V x (Function.update (Function.update α i σ) j τ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by
          rw [Function.update_comm hji τ σ α]; ring
      have hswap2 : (∑ σ : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x σ n (α j) * christoffel4 g x τ m (α i) *
            V x (Function.update (Function.update α j σ) i τ)) =
          ∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x σ m (α i) * christoffel4 g x τ n (α j) *
              V x (Function.update (Function.update α i σ) j τ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by
          rw [Function.update_comm hji τ σ α]; ring
      rw [hswap1, hswap2]; ring
    rw [hoff, add_zero]
  have hQ_diag : ∀ j : Fin k, Q_ij j j =
      ∑ τ : Fin 4,
        (∑ σ : Fin 4,
          (christoffel4 g x σ m (α j) * christoffel4 g x τ n σ -
           christoffel4 g x σ n (α j) * christoffel4 g x τ m σ)) *
        V x (Function.update α j τ) := by
    intro j; dsimp [Q_ij]
    simp_rw [Function.update_self, Function.update_idem]
    have h1 : (∑ σ : Fin 4, ∑ τ : Fin 4,
        christoffel4 g x σ m (α j) * christoffel4 g x τ n σ * V x (Function.update α j τ)) =
        ∑ τ : Fin 4, ∑ σ : Fin 4,
          (christoffel4 g x σ m (α j) * christoffel4 g x τ n σ) * V x (Function.update α j τ) :=
      Finset.sum_comm
    have h2 : (∑ σ : Fin 4, ∑ τ : Fin 4,
        christoffel4 g x σ n (α j) * christoffel4 g x τ m σ * V x (Function.update α j τ)) =
        ∑ τ : Fin 4, ∑ σ : Fin 4,
          (christoffel4 g x σ n (α j) * christoffel4 g x τ m σ) * V x (Function.update α j τ) :=
      Finset.sum_comm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (sub_mul _ _ _).symm
  simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have halg :
      (pderiv4 n (pderiv4 m (fun y => V y α)) x -
        ((∑ j : Fin k, ∑ τ : Fin 4,
            pderiv4 m (fun y => christoffel4 g y τ n (α j)) x * V x (Function.update α j τ)) +
         (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ n (α j) * pderiv4 m (fun y => V y (Function.update α j τ)) x)) -
        (∑ τ : Fin 4, christoffel4 g x τ m n * covDeriv04 g k V x (Fin.cons τ α)) -
        ((∑ j : Fin k, ∑ σ : Fin 4,
            christoffel4 g x σ m (α j) * pderiv4 n (fun y => V y (Function.update α j σ)) x) -
         (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
            ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
              V x (Function.update (Function.update α j σ) i τ)))) -
      (pderiv4 n (pderiv4 m (fun y => V y α)) x -
        ((∑ j : Fin k, ∑ τ : Fin 4,
            pderiv4 n (fun y => christoffel4 g y τ m (α j)) x * V x (Function.update α j τ)) +
         (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ m (α j) * pderiv4 n (fun y => V y (Function.update α j τ)) x)) -
        (∑ τ : Fin 4, christoffel4 g x τ m n * covDeriv04 g k V x (Fin.cons τ α)) -
        ((∑ j : Fin k, ∑ σ : Fin 4,
            christoffel4 g x σ n (α j) * pderiv4 m (fun y => V y (Function.update α j σ)) x) -
         (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
            ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
              V x (Function.update (Function.update α j σ) i τ)))) =
      ((∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
          ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ)) -
       (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
          ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ))) -
      (∑ j : Fin k, ∑ τ : Fin 4,
        (pderiv4 m (fun y => christoffel4 g y τ n (α j)) x -
         pderiv4 n (fun y => christoffel4 g y τ m (α j)) x) *
        V x (Function.update α j τ)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  rw [halg, hQ_off]
  simp_rw [hQ_diag]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold riemann4
  have hcs_sum :
      (∑ σ : Fin 4, (christoffel4 g x τ m σ * christoffel4 g x σ n (α j) -
        christoffel4 g x τ n σ * christoffel4 g x σ m (α j))) =
      -(∑ σ : Fin 4, (christoffel4 g x σ m (α j) * christoffel4 g x τ n σ -
        christoffel4 g x σ n (α j) * christoffel4 g x τ m σ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hcs_sum]; ring

/-- Lowered Riemann tensor viewed as a `(0, 4)` tensor field `riemannTensor04 g : Tensor04 4`. -/
def riemannTensor04 (g : Sym2Field4) : Tensor04 4 :=
  fun x idx => riemannLow4 g x (idx 0) (idx 1) (idx 2) (idx 3)

/-- Vanishing Lie derivative `ℒ_X R = 0` of the lowered Riemann tensor along any Killing field `X`. -/
lemma lieDeriv04_riemannLow4_eq_zero_of_killing
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    lieDeriv04 X 4 (riemannTensor04 g) x ![a, b, c, d] = 0 := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hΓX_zero : ∀ z ∈ U, ∀ p q r : Fin 4, deformConnUp4 g X z p q r = 0 := by
    intro z hz p q r
    let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
    have hπ0_zero : ∀ u m n : Fin 4, covDeriv04 g 2 π0 z (Fin.cons u ![m, n]) = 0 := by
      intro u m n
      rw [covDeriv04_cons]
      have hev : (fun y => π0 y ![m, n]) =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact hX.killing y hy m n
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      have hterm0 : ∀ (j : Fin 2) (τ : Fin 4), π0 z (Function.update ![m, n] j τ) = 0 :=
        fun j τ => hX.killing z hz _ _
      simp [hterm0]
    unfold deformConnUp4
    refine Finset.sum_eq_zero fun μ _ => ?_
    unfold deformConnLow4; dsimp only
    rw [hπ0_zero, hπ0_zero, hπ0_zero]; ring
  have hR_up : ∀ s : Fin 4,
      (∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => riemann4 g y s b c d) x) -
        (∑ r : Fin 4, riemann4 g x r b c d * pderiv4 r (fun y => X y s) x) +
        (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d) +
        (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d) +
        (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ) = 0 := by
    intro s
    let Es : Tensor04 1 := fun _ idx => if idx 0 = s then 1 else 0
    have hEs_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Es y γ) U :=
      fun _ => contDiffOn_const
    have hDEs_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 Es y γ) U :=
      contDiffOn_covDeriv04 hU hg.smooth hdet hEs_cd
    have hLEs_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 X 1 Es y γ) U :=
      contDiffOn_lieDeriv04 hU hX.smooth hEs_cd
    have hcomm1 : ∀ z ∈ U, ∀ u v : Fin 4,
        covDeriv04 g 1 (lieDeriv04 X 1 Es) z ![u, v] =
          lieDeriv04 X 2 (covDeriv04 g 1 Es) z ![u, v] := by
      intro z hz u v
      have hc := covDeriv04_lieDeriv04_comm hg (fun μ => (hX.smooth μ).of_le (by simp))
        (fun γ => (hEs_cd γ).of_le (by simp)) hz u ![v]
      simp_rw [hΓX_zero z hz] at hc
      have hcons : Fin.cons u ![v] = ![u, v] := by ext i; fin_cases i <;> rfl
      rw [hcons] at hc; simp at hc; linarith
    have hcomm2 : ∀ u v : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![u, v, b] =
          lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![u, v, b] := by
      intro u v
      have hc2 := covDeriv04_lieDeriv04_comm hg (fun μ => (hX.smooth μ).of_le (by simp))
        (fun γ => (hDEs_cd γ).of_le (by simp)) hx u ![v, b]
      simp_rw [hΓX_zero x hx] at hc2
      have hcons2 : Fin.cons u ![v, b] = ![u, v, b] := by ext i; fin_cases i <;> rfl
      rw [hcons2] at hc2; simp at hc2
      have hD_congr : covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![u, v, b] =
          covDeriv04 g 2 (lieDeriv04 X 2 (covDeriv04 g 1 Es)) x ![u, v, b] := by
        rw [← hcons2, covDeriv04_cons, covDeriv04_cons]
        have hev : (fun y => covDeriv04 g 1 (lieDeriv04 X 1 Es) y ![v, b]) =ᶠ[nhds x]
            (fun y => lieDeriv04 X 2 (covDeriv04 g 1 Es) y ![v, b]) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact hcomm1 y hy v b
        rw [pderiv4_eq_of_eventuallyEq hev u]; congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
        congr 1
        have h2eq : ∀ γ : Fin 2 → Fin 4, γ = ![γ 0, γ 1] := by
          intro γ; ext i; fin_cases i <;> rfl
        rw [h2eq (Function.update ![v, b] j τ)]
        exact hcomm1 x hx _ _
      linarith
    have hric_Es : ∀ z ∈ U, ∀ p q r : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 Es) z ![p, q, r] -
          covDeriv04 g 2 (covDeriv04 g 1 Es) z ![q, p, r] =
        -riemann4 g z s r p q := by
      intro z hz p q r
      have hr := covDeriv04_comm hg (fun γ => (hEs_cd γ).of_le (by simp)) hz p q ![r]
      have hc1 : Fin.cons p (Fin.cons q ![r]) = ![p, q, r] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons q (Fin.cons p ![r]) = ![q, p, r] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hupd : ∀ τ : Fin 4, Es z (Function.update ![r] 0 τ) = if τ = s then 1 else 0 := by
        intro τ; dsimp [Es]; simp
      simp_rw [Matrix.cons_val_zero, hupd] at hr
      simpa using hr
    have hric_LEs :
        covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![c, d, b] -
          covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![d, c, b] =
        -∑ r : Fin 4, riemann4 g x r b c d * pderiv4 r (fun y => X y s) x := by
      have hr := covDeriv04_comm hg (fun γ => (hLEs_cd γ).of_le (by simp)) hx c d ![b]
      have hc1 : Fin.cons c (Fin.cons d ![b]) = ![c, d, b] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons d (Fin.cons c ![b]) = ![d, c, b] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hLEs_val : ∀ r : Fin 4,
          lieDeriv04 X 1 Es x (Function.update ![b] 0 r) = pderiv4 r (fun y => X y s) x := by
        intro r; unfold lieDeriv04 Es; rw [Fin.sum_univ_one]; simp [pderiv4_const]
      simp_rw [Matrix.cons_val_zero, hLEs_val] at hr
      exact hr
    have hsub_L :
        lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![c, d, b] -
          lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![d, c, b] =
        -((∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => riemann4 g y s b c d) x) +
          (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d) +
          (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ) +
          (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d)) := by
      unfold lieDeriv04
      have hDD_diff : ∀ γ : Fin 3 → Fin 4,
          DifferentiableAt ℝ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y γ) x := fun γ =>
        (((contDiffOn_covDeriv04 hU hg.smooth hdet hDEs_cd γ).contDiffAt
          (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hp_sub : ∀ ρ : Fin 4,
          pderiv4 ρ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![c, d, b]) x -
            pderiv4 ρ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![d, c, b]) x =
          -pderiv4 ρ (fun y => riemann4 g y s b c d) x := by
        intro ρ
        rw [← pderiv4_sub (hDD_diff ![c, d, b]) (hDD_diff ![d, c, b]) ρ]
        have hev : (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![c, d, b] -
            covDeriv04 g 2 (covDeriv04 g 1 Es) y ![d, c, b]) =ᶠ[nhds x]
            (fun y => -riemann4 g y s b c d) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact hric_Es y hy c d b
        rw [pderiv4_eq_of_eventuallyEq hev ρ, pderiv4_neg ρ]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have hu0a : ∀ ρ : Fin 4, Function.update ![c, d, b] 0 ρ = ![ρ, d, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu1a : ∀ ρ : Fin 4, Function.update ![c, d, b] 1 ρ = ![c, ρ, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu2a : ∀ ρ : Fin 4, Function.update ![c, d, b] 2 ρ = ![c, d, ρ] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu0b : ∀ ρ : Fin 4, Function.update ![d, c, b] 0 ρ = ![ρ, c, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu1b : ∀ ρ : Fin 4, Function.update ![d, c, b] 1 ρ = ![d, ρ, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu2b : ∀ ρ : Fin 4, Function.update ![d, c, b] 2 ρ = ![d, c, ρ] := by
        intro ρ; ext i; fin_cases i <;> simp
      dsimp
      simp_rw [hu0a, hu1a, hu2a, hu0b, hu1b, hu2b]
      have hcomb_p :
          (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![c, d, b]) x) -
          (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![d, c, b]) x) =
          -∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => riemann4 g y s b c d) x := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ _ => by rw [← mul_sub, hp_sub σ, mul_neg]
      have hc_sum :
          (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![ρ, d, b]) -
          (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![d, ρ, b]) =
          -∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_sub, hric_Es x hx ρ d b, mul_neg]
      have hd_sum :
          (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![c, ρ, b]) -
          (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![ρ, c, b]) =
          -∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_sub, hric_Es x hx c ρ b, mul_neg]
      have hb_sum :
          (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![c, d, ρ]) -
          (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![d, c, ρ]) =
          -∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_sub, hric_Es x hx c d ρ, mul_neg]
      linarith
    have heq :
        covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![c, d, b] -
          covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![d, c, b] =
        lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![c, d, b] -
          lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![d, c, b] := by
      rw [hcomm2 c d, hcomm2 d c]
    linarith
  unfold lieDeriv04 riemannTensor04
  conv_lhs => arg 2; rw [Fin.sum_univ_four]
  have hu0 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 0 ρ = ![ρ, b, c, d] := by
    intro ρ; ext i; fin_cases i <;> simp
  have hu1 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 1 ρ = ![a, ρ, c, d] := by
    intro ρ; ext i; fin_cases i <;> simp
  have hu2 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 2 ρ = ![a, b, ρ, d] := by
    intro ρ; ext i; fin_cases i <;> simp
  have hu3 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 3 ρ = ![a, b, c, ρ] := by
    intro ρ; ext i; fin_cases i <;> simp
  simp_rw [hu0, hu1, hu2, hu3]
  dsimp
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hr_diff : ∀ s : Fin 4, DifferentiableAt ℝ (fun y => riemann4 g y s b c d) x := fun s =>
    (((contDiffOn_riemann4 hU hg.smooth hdet s b c d).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hd_Rlow : ∀ ρ : Fin 4,
      pderiv4 ρ (fun y => riemannLow4 g y a b c d) x =
        ∑ s : Fin 4, (pderiv4 ρ (fun y => g y a s) x * riemann4 g x s b c d +
          g x a s * pderiv4 ρ (fun y => riemann4 g y s b c d) x) := by
    intro ρ; unfold riemannLow4
    rw [pderiv4_sum univ (fun s _ => (hg_diff a s).fun_mul (hr_diff s)) ρ]
    exact Finset.sum_congr rfl fun s _ => pderiv4_mul (hg_diff a s) (hr_diff s) ρ
  simp_rw [hd_Rlow]
  unfold riemannLow4
  have hk_sum : ∑ s : Fin 4, lieDerivMetric4 X g x a s * riemann4 g x s b c d = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hX.killing x hx a s, zero_mul]
  have hup_sum : ∑ s : Fin 4, g x a s *
      ((∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => riemann4 g y s b c d) x) -
        (∑ r : Fin 4, riemann4 g x r b c d * pderiv4 r (fun y => X y s) x) +
        (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d) +
        (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d) +
        (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ)) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hR_up s, mul_zero]
  unfold lieDerivMetric4 at hk_sum
  have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
    simpa [Matrix.transpose_apply] using this
  simp only [Fin.sum_univ_four] at hk_sum hup_sum ⊢
  simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3] at hk_sum hup_sum ⊢
  linarith

/-- **Second Bianchi Identity** for the lowered Riemann tensor `R_{abcd}`:
`(D_e R)_{abcd} + (D_c R)_{abde} + (D_d R)_{abec} = 0`. -/
theorem riemannLow4_bianchi2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {x : Vec4} (hx : x ∈ U) (e a b c d : Fin 4) :
    covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, d] +
    covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, e] +
    covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, c] = 0 := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  let U_vec : VecField4 := fun y r =>
    basisVec4 a r - ∑ m : Fin 4, (y m - x m) * christoffel4 g x r m a
  have hU_vec_x : ∀ r : Fin 4, U_vec x r = basisVec4 a r := by
    intro r; dsimp [U_vec]; simp
  have hU_vec_cd : ∀ r : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun y => U_vec y r) := by
    intro r; dsimp [U_vec]
    refine contDiff_const.sub (ContDiff.sum fun m _ => ?_)
    exact ((contDiff_coord4 m).sub contDiff_const).mul contDiff_const
  have hdU_vec_x : ∀ u r : Fin 4, pderiv4 u (fun y => U_vec y r) x = -christoffel4 g x r u a := by
    intro u r; dsimp [U_vec]
    have hdiff_m : ∀ m : Fin 4,
        DifferentiableAt ℝ (fun y : Vec4 => (y m - x m) * christoffel4 g x r m a) x :=
      fun m => ((differentiableAt_coord4 m x).fun_sub (differentiableAt_const _)).fun_mul
        (differentiableAt_const _)
    rw [pderiv4_sub (differentiableAt_const _) (DifferentiableAt.fun_sum fun m _ => hdiff_m m) u,
        pderiv4_const, zero_sub, pderiv4_sum univ (fun m _ => hdiff_m m) u]
    congr 1
    have hterm : ∀ m : Fin 4,
        pderiv4 u (fun y : Vec4 => (y m - x m) * christoffel4 g x r m a) x =
          (if m = u then 1 else 0) * christoffel4 g x r m a := by
      intro m
      rw [pderiv4_mul ((differentiableAt_coord4 m x).fun_sub (differentiableAt_const _))
            (differentiableAt_const _) u,
          pderiv4_sub (differentiableAt_coord4 m x) (differentiableAt_const _) u,
          pderiv4_coord u m, pderiv4_const, pderiv4_const, sub_zero, mul_zero, add_zero]
    simp_rw [hterm]; simp
  have hcovU_x : ∀ u r : Fin 4,
      pderiv4 u (fun y => U_vec y r) x + ∑ τ : Fin 4, christoffel4 g x r u τ * U_vec x τ = 0 := by
    intro u r; rw [hdU_vec_x u r]; simp_rw [hU_vec_x, basisVec4_apply]; simp
  let V : Tensor04 1 := fun y idx => ∑ r : Fin 4, g y (idx 0) r * U_vec y r
  have hV_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => V y γ) U := by
    intro γ; dsimp [V]
    exact ContDiffOn.sum fun r _ => (hg.smooth (γ 0) r).mul (hU_vec_cd r).contDiffOn
  have hDV_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 V y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hV_cd
  have hDV_x : ∀ idx : Fin 2 → Fin 4, covDeriv04 g 1 V x idx = 0 := by
    intro idx
    have hcons : idx = Fin.cons (idx 0) ![idx 1] := by ext i; fin_cases i <;> rfl
    rw [hcons, covDeriv04_cons, Fin.sum_univ_one]
    have hg_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => g y (idx 1) r) x := fun r =>
      (((hg.smooth (idx 1) r).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hU_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => U_vec y r) x := fun r =>
      ((hU_vec_cd r).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hdV : pderiv4 (idx 0) (fun y => V y ![idx 1]) x =
        ∑ r : Fin 4, (pderiv4 (idx 0) (fun y => g y (idx 1) r) x * U_vec x r +
          g x (idx 1) r * pderiv4 (idx 0) (fun y => U_vec y r) x) := by
      dsimp [V]
      rw [pderiv4_sum univ (fun r _ => (hg_diff r).fun_mul (hU_diff r)) (idx 0)]
      exact Finset.sum_congr rfl fun r _ => pderiv4_mul (hg_diff r) (hU_diff r) (idx 0)
    rw [hdV]
    simp_rw [pderiv4_metric_eq_christoffel_sum hg hx (idx 0) (idx 1), Matrix.cons_val_zero]
    have hupd : ∀ τ : Fin 4, V x (Function.update ![idx 1] 0 τ) = ∑ r : Fin 4, g x τ r * U_vec x r := by
      intro τ; dsimp [V]; simp
    simp_rw [hupd]
    have hsum_cu : ∑ r : Fin 4, g x (idx 1) r *
        (pderiv4 (idx 0) (fun y => U_vec y r) x +
          ∑ τ : Fin 4, christoffel4 g x r (idx 0) τ * U_vec x τ) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hcovU_x (idx 0) r, mul_zero]
    simp only [Fin.sum_univ_four] at hsum_cu ⊢; linarith
  have hD_comm : ∀ u p q : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![u, p, q, b] -
        covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![u, q, p, b] =
      -covDeriv04 g 4 (riemannTensor04 g) x ![u, a, b, p, q] := by
    intro u p q
    have hric_V : ∀ y ∈ U, ∀ m n k : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 V) y ![m, n, k] -
          covDeriv04 g 2 (covDeriv04 g 1 V) y ![n, m, k] =
        -∑ r : Fin 4, riemannLow4 g y r k m n * U_vec y r := by
      intro y hy m n k
      have hr := covDeriv04_comm hg (fun γ => (hV_cd γ).of_le (by simp)) hy m n ![k]
      have hc1 : Fin.cons m (Fin.cons n ![k]) = ![m, n, k] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons n (Fin.cons m ![k]) = ![n, m, k] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hupd : ∀ τ : Fin 4, V y (Function.update ![k] 0 τ) = ∑ r : Fin 4, g y τ r * U_vec y r := by
        intro τ; dsimp [V]; simp
      simp_rw [Matrix.cons_val_zero, hupd] at hr
      rw [hr]; unfold riemannLow4
      have hgy : ∀ s r : Fin 4, g y s r = g y r s := fun s r => by
        have := congr_fun (congr_fun (hg.lorentzian y hy).symm r) s
        simpa [Matrix.transpose_apply] using this
      simp only [Fin.sum_univ_four]
      simp_rw [hgy 0 1, hgy 0 2, hgy 0 3, hgy 1 2, hgy 1 3, hgy 2 3]; ring
    have hc1 : (![u, p, q, b] : Fin 4 → Fin 4) = Fin.cons u ![p, q, b] := by
      ext i; fin_cases i <;> rfl
    have hc2 : (![u, q, p, b] : Fin 4 → Fin 4) = Fin.cons u ![q, p, b] := by
      ext i; fin_cases i <;> rfl
    have hcR : (![u, a, b, p, q] : Fin 5 → Fin 4) = Fin.cons u ![a, b, p, q] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, hcR, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hDD_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![p, q, b]) U :=
      contDiffOn_covDeriv04 hU hg.smooth hdet hDV_cd ![p, q, b]
    have hDD_cd' : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![q, p, b]) U :=
      contDiffOn_covDeriv04 hU hg.smooth hdet hDV_cd ![q, p, b]
    have hd_sub :
        pderiv4 u (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![p, q, b]) x -
          pderiv4 u (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![q, p, b]) x =
        -pderiv4 u (fun y => riemannLow4 g y a b p q) x +
          ∑ r : Fin 4, riemannLow4 g x r b p q * christoffel4 g x r u a := by
      rw [← pderiv4_sub
        (((hDD_cd.contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
        (((hDD_cd'.contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero) u]
      have hev : (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![p, q, b] -
          covDeriv04 g 2 (covDeriv04 g 1 V) y ![q, p, b]) =ᶠ[nhds x]
          (fun y => -∑ r : Fin 4, riemannLow4 g y r b p q * U_vec y r) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hric_V y hy p q b
      have hR_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y r b p q) x :=
        fun r => (((contDiffOn_riemannLow4 hU hg.smooth hdet r b p q).contDiffAt
          (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hU_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => U_vec y r) x :=
        fun r => ((hU_vec_cd r).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_neg u,
          pderiv4_sum univ (fun r _ => (hR_diff r).fun_mul (hU_diff r)) u]
      have hexp : ∑ r : Fin 4, pderiv4 u (fun y => riemannLow4 g y r b p q * U_vec y r) x =
          pderiv4 u (fun y => riemannLow4 g y a b p q) x -
            ∑ r : Fin 4, riemannLow4 g x r b p q * christoffel4 g x r u a := by
        have hs : ∀ r : Fin 4, pderiv4 u (fun y => riemannLow4 g y r b p q * U_vec y r) x =
            pderiv4 u (fun y => riemannLow4 g y r b p q) x * basisVec4 a r +
              riemannLow4 g x r b p q * (-christoffel4 g x r u a) := by
          intro r
          rw [pderiv4_mul (hR_diff r) (hU_diff r) u, hU_vec_x r, hdU_vec_x u r]
        simp_rw [hs, Finset.sum_add_distrib, basisVec4_apply]; simp; ring
      rw [hexp]; ring
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    conv_rhs => rw [Fin.sum_univ_four]
    have hu3_0 : ∀ (m n : Fin 4) (τ : Fin 4), Function.update ![m, n, b] 0 τ = ![τ, n, b] := by
      intro m n τ; ext i; fin_cases i <;> simp
    have hu3_1 : ∀ (m n : Fin 4) (τ : Fin 4), Function.update ![m, n, b] 1 τ = ![m, τ, b] := by
      intro m n τ; ext i; fin_cases i <;> simp
    have hu3_2 : ∀ (m n : Fin 4) (τ : Fin 4), Function.update ![m, n, b] 2 τ = ![m, n, τ] := by
      intro m n τ; ext i; fin_cases i <;> simp
    have hu4_0 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 0 τ = ![τ, b, p, q] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu4_1 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 1 τ = ![a, τ, p, q] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu4_2 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 2 τ = ![a, b, τ, q] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu4_3 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 3 τ = ![a, b, p, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    have hr4 : ∀ (z : Vec4) (m1 m2 m3 m4 : Fin 4), riemannTensor04 g z ![m1, m2, m3, m4] = riemannLow4 g z m1 m2 m3 m4 := fun _ _ _ _ _ => rfl
    simp_rw [hu3_0, hu3_1, hu3_2, hu4_0, hu4_1, hu4_2, hu4_3, hr4]
    dsimp
    have hric_x : ∀ m n k : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 V) x ![m, n, k] -
          covDeriv04 g 2 (covDeriv04 g 1 V) x ![n, m, k] =
        -riemannLow4 g x a k m n := by
      intro m n k; rw [hric_V x hx m n k]; simp_rw [hU_vec_x, basisVec4_apply]; simp
    have hs_p :
        (∑ τ : Fin 4, christoffel4 g x τ u p * covDeriv04 g 2 (covDeriv04 g 1 V) x ![τ, q, b]) -
        (∑ τ : Fin 4, christoffel4 g x τ u p * covDeriv04 g 2 (covDeriv04 g 1 V) x ![q, τ, b]) =
        -∑ τ : Fin 4, christoffel4 g x τ u p * riemannLow4 g x a b τ q := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [← mul_sub, hric_x τ q b, mul_neg]
    have hs_q :
        (∑ τ : Fin 4, christoffel4 g x τ u q * covDeriv04 g 2 (covDeriv04 g 1 V) x ![p, τ, b]) -
        (∑ τ : Fin 4, christoffel4 g x τ u q * covDeriv04 g 2 (covDeriv04 g 1 V) x ![τ, p, b]) =
        -∑ τ : Fin 4, christoffel4 g x τ u q * riemannLow4 g x a b p τ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [← mul_sub, hric_x p τ b, mul_neg]
    have hs_b :
        (∑ τ : Fin 4, christoffel4 g x τ u b * covDeriv04 g 2 (covDeriv04 g 1 V) x ![p, q, τ]) -
        (∑ τ : Fin 4, christoffel4 g x τ u b * covDeriv04 g 2 (covDeriv04 g 1 V) x ![q, p, τ]) =
        -∑ τ : Fin 4, christoffel4 g x τ u b * riemannLow4 g x a τ p q := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [← mul_sub, hric_x p q τ, mul_neg]
    have hs_a :
        ∑ r : Fin 4, riemannLow4 g x r b p q * christoffel4 g x r u a =
          ∑ τ : Fin 4, christoffel4 g x τ u a * riemannLow4 g x τ b p q :=
      Finset.sum_congr rfl fun τ _ => mul_comm _ _
    linarith
  have hcomm_DV_zero : ∀ u v w : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![u, v, w, b] -
        covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![v, u, w, b] = 0 := by
    intro u v w
    have hr := covDeriv04_comm hg (fun γ => (hDV_cd γ).of_le (by simp)) hx u v ![w, b]
    have hc1 : Fin.cons u (Fin.cons v ![w, b]) = ![u, v, w, b] := by ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons v (Fin.cons u ![w, b]) = ![v, u, w, b] := by ext i; fin_cases i <;> rfl
    rw [hc1, hc2] at hr; simp_rw [hDV_x] at hr; simpa using hr
  have h1 := hD_comm e c d
  have h2 := hD_comm c d e
  have h3 := hD_comm d e c
  have hz1 := hcomm_DV_zero e c d
  have hz2 := hcomm_DV_zero c d e
  have hz3 := hcomm_DV_zero d e c
  linarith

/-- Metric-compatibility of the inverse metric `g⁻¹`:
`∂_u g^{ab} = - ∑_τ (Γ^a_{uτ} g^{τb} + Γ^b_{uτ} g^{aτ})`. -/
lemma pderiv4_inv_metric_eq_christoffel_sum {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (u a b : Fin 4) :
    pderiv4 u (fun z => (g z)⁻¹ a b) x =
      -∑ τ : Fin 4, (christoffel4 g x a u τ * (g x)⁻¹ τ b + christoffel4 g x b u τ * (g x)⁻¹ a τ) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  rw [pderiv4_matrix_inv_entry4 hu hg_diff u a b]
  simp_rw [pderiv4_metric_eq_christoffel_sum hg hx u]
  have hGinv_left : ∀ τ : Fin 4,
      (∑ p : Fin 4, (g x)⁻¹ a p * g x τ p) = if a = τ then 1 else 0 := by
    intro τ
    have hgs : ∀ r s : Fin 4, g x r s = g x s r := fun r s => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm s) r
      simpa [Matrix.transpose_apply] using this
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) a) τ
    rw [Matrix.mul_apply, Matrix.one_apply] at hm
    rw [← hm]
    exact Finset.sum_congr rfl fun p _ => by rw [hgs τ p]
  have hGinv_right : ∀ τ : Fin 4,
      (∑ q : Fin 4, g x τ q * (g x)⁻¹ q b) = if τ = b then 1 else 0 := by
    intro τ
    have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x) hu) τ) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hexp1 :
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ a p *
        (∑ τ : Fin 4, (christoffel4 g x τ u p * g x τ q + christoffel4 g x τ u q * g x p τ)) *
        (g x)⁻¹ q b) =
      (∑ p : Fin 4, ∑ τ : Fin 4, (g x)⁻¹ a p * christoffel4 g x τ u p *
        (∑ q : Fin 4, g x τ q * (g x)⁻¹ q b)) +
      (∑ q : Fin 4, ∑ τ : Fin 4, (∑ p : Fin 4, (g x)⁻¹ a p * g x τ p) *
        christoffel4 g x τ u q * (g x)⁻¹ q b) := by
    trans (∑ p : Fin 4, ∑ q : Fin 4, ∑ τ : Fin 4,
      ((g x)⁻¹ a p * christoffel4 g x τ u p * (g x τ q * (g x)⁻¹ q b) +
       ((g x)⁻¹ a p * g x p τ) * christoffel4 g x τ u q * (g x)⁻¹ q b))
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => by ring
    · have hgs : ∀ r s : Fin 4, g x r s = g x s r := fun r s => by
        have := congr_fun (congr_fun (hg.lorentzian x hx).symm s) r
        simpa [Matrix.transpose_apply] using this
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [hgs p τ]
  rw [hexp1]
  have hL1 : (∑ p : Fin 4, ∑ τ : Fin 4,
      (g x)⁻¹ a p * christoffel4 g x τ u p * (∑ q : Fin 4, g x τ q * (g x)⁻¹ q b)) =
      ∑ τ : Fin 4, christoffel4 g x b u τ * (g x)⁻¹ a τ := by
    simp_rw [hGinv_right]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  have hL2 : (∑ q : Fin 4, ∑ τ : Fin 4,
      (∑ p : Fin 4, (g x)⁻¹ a p * g x τ p) * christoffel4 g x τ u q * (g x)⁻¹ q b) =
      ∑ τ : Fin 4, christoffel4 g x a u τ * (g x)⁻¹ τ b := by
    simp_rw [hGinv_left]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => add_comm _ _

/-- Metric compatibility of covariant differentiation with `g^{ea}` contraction on any two distinct
slots `(j₁, j₂)` of a `C¹` `(0, k)` tensor `T`: if the `(j₁, j₂)`-trace vanishes identically on `U`,
then the `(j₁, j₂)`-trace of `D_w T` also vanishes at every `x ∈ U`. -/
private lemma covDeriv04_trace_zero_of_trace_zero
    {g : Sym2Field4} {U : Set Vec4} {k : ℕ} {T : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hT : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 1 (fun y => T y α) U)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂)
    (htrace : ∀ y ∈ U, ∀ β : Fin k → Fin 4,
      ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update β j₁ e) j₂ a) = 0)
    {x : Vec4} (hx : x ∈ U) (w : Fin 4) (α : Fin k → Fin 4) :
    ∑ e : Fin 4, ∑ a : Fin 4,
      (g x)⁻¹ e a *
        covDeriv04 g k T x (Fin.cons w (Function.update (Function.update α j₁ e) j₂ a)) = 0 := by
  have hU := hg.open_domain
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hgi_diff : ∀ e a : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ e a) x :=
    fun e a => differentiableAt_matrix_inv_entry4 hg_diff hu e a
  have hT_diff : ∀ γ : Fin k → Fin 4, DifferentiableAt ℝ (fun z => T z γ) x :=
    fun γ => ((hT γ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hd_zero :
      pderiv4 w (fun y => ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update α j₁ e) j₂ a)) x = 0 := by
    have hev : (fun y => ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update α j₁ e) j₂ a)) =ᶠ[nhds x]
        fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact htrace y hy α
    rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_const]
  rw [pderiv4_sum univ (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      (hgi_diff e a).fun_mul (hT_diff _)) w] at hd_zero
  have hexp_d :
      (∑ e : Fin 4, pderiv4 w (fun y => ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update α j₁ e) j₂ a)) x) =
      (∑ e : Fin 4, ∑ a : Fin 4,
        pderiv4 w (fun y => (g y)⁻¹ e a) x *
          T x (Function.update (Function.update α j₁ e) j₂ a)) +
      (∑ e : Fin 4, ∑ a : Fin 4,
        (g x)⁻¹ e a *
          pderiv4 w (fun y => T y (Function.update (Function.update α j₁ e) j₂ a)) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pderiv4_sum univ (fun a _ => (hgi_diff e a).fun_mul (hT_diff _)) w,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => pderiv4_mul (hgi_diff e a) (hT_diff _) w
  rw [hexp_d] at hd_zero
  simp_rw [pderiv4_inv_metric_eq_christoffel_sum hg hx w] at hd_zero
  simp_rw [covDeriv04_cons, mul_sub, Finset.sum_sub_distrib]
  -- Show the Christoffel sum over `j : Fin k` equals the `-∂_w g^{ea}` sum (slots `j = j₁, j₂` match, `j ∉ {j₁, j₂}` vanish by `htrace`)
  have hconn_eq :
      (∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a *
        ∑ j : Fin k, ∑ τ : Fin 4,
          christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
            T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
      ∑ e : Fin 4, ∑ a : Fin 4,
        (∑ τ : Fin 4, (christoffel4 g x e w τ * (g x)⁻¹ τ a +
          christoffel4 g x a w τ * (g x)⁻¹ e τ)) *
          T x (Function.update (Function.update α j₁ e) j₂ a) := by
    have hpull2 :
        (∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a *
          ∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
        ∑ j : Fin k, ∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
          (g x)⁻¹ e a *
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ) := by
      trans (∑ e : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4, ∑ a : Fin 4,
        (g x)⁻¹ e a *
          christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
            T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ))
      · refine Finset.sum_congr rfl fun e _ => ?_
        trans (∑ a : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
          (g x)⁻¹ e a *
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hpull2]
    have hj_term : ∀ j : Fin k,
        (∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
          (g x)⁻¹ e a *
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
        (if j = j₁ then
          ∑ e : Fin 4, ∑ a : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x e w τ * (g x)⁻¹ τ a *
              T x (Function.update (Function.update α j₁ e) j₂ a) else 0) +
        (if j = j₂ then
          ∑ e : Fin 4, ∑ a : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x a w τ * (g x)⁻¹ e τ *
              T x (Function.update (Function.update α j₁ e) j₂ a) else 0) := by
      intro j
      by_cases h1 : j = j₁
      · subst h1
        simp only [↓reduceIte, hj, add_zero]
        have hupd1 : ∀ e a τ : Fin 4,
            Function.update (Function.update α j e) j₂ a j = e ∧
            Function.update (Function.update (Function.update α j e) j₂ a) j τ =
              Function.update (Function.update α j τ) j₂ a := by
          intro e a τ
          refine ⟨by rw [Function.update_of_ne hj, Function.update_self], ?_⟩
          ext m
          by_cases hm2 : m = j₂
          · subst hm2; simp [Ne.symm hj]
          · by_cases hm1 : m = j
            · subst hm1; simp [hm2]
            · simp [hm1, hm2]
        have hrew1 :
            (∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
              (g x)⁻¹ e a *
                christoffel4 g x τ w (Function.update (Function.update α j e) j₂ a j) *
                  T x (Function.update (Function.update (Function.update α j e) j₂ a) j τ)) =
            ∑ e : Fin 4, ∑ τ : Fin 4, ∑ a : Fin 4,
              christoffel4 g x e w τ * (g x)⁻¹ τ a *
                T x (Function.update (Function.update α j e) j₂ a) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ =>
            Finset.sum_congr rfl fun a _ => by
              rw [(hupd1 τ a e).1, (hupd1 τ a e).2]; ring
        rw [hrew1]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
      · by_cases h2 : j = j₂
        · subst h2
          simp only [h1, ↓reduceIte, zero_add]
          have hupd2 : ∀ e a τ : Fin 4,
              Function.update (Function.update α j₁ e) j a j = a ∧
              Function.update (Function.update (Function.update α j₁ e) j a) j τ =
                Function.update (Function.update α j₁ e) j τ := by
            intro e a τ
            exact ⟨by simp, by simp⟩
          have hrew2 :
              (∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
                (g x)⁻¹ e a *
                  christoffel4 g x τ w (Function.update (Function.update α j₁ e) j a j) *
                    T x (Function.update (Function.update (Function.update α j₁ e) j a) j τ)) =
              ∑ a : Fin 4, ∑ e : Fin 4, ∑ τ : Fin 4,
                christoffel4 g x a w τ * (g x)⁻¹ e τ *
                  T x (Function.update (Function.update α j₁ e) j a) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
              Finset.sum_congr rfl fun τ _ => by
                rw [(hupd2 e τ a).1, (hupd2 e τ a).2]; ring
          rw [hrew2, Finset.sum_comm]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hupd3 : ∀ e a : Fin 4,
              Function.update (Function.update α j₁ e) j₂ a j = α j ∧
              Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ =
                Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a := by
            intro e a
            refine ⟨by rw [Function.update_of_ne h2, Function.update_of_ne h1], ?_⟩
            ext m
            by_cases hmj : m = j
            · subst hmj; simp [h1, h2]
            · by_cases hm2 : m = j₂
              · subst hm2; simp [hmj]
              · by_cases hm1 : m = j₁
                · subst hm1; simp [hmj, hm2]
                · simp [hmj, hm2, hm1]
          have hrew3 :
              (∑ e : Fin 4, ∑ a : Fin 4,
                (g x)⁻¹ e a *
                  christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
                    T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
              ∑ e : Fin 4, ∑ a : Fin 4,
                (g x)⁻¹ e a * christoffel4 g x τ w (α j) *
                  T x (Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a) :=
            Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by
              rw [(hupd3 e a).1, (hupd3 e a).2]
          rw [hrew3]
          have hpull_c :
              (∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a * christoffel4 g x τ w (α j) *
                T x (Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a)) =
              christoffel4 g x τ w (α j) *
                ∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a *
                  T x (Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
          rw [hpull_c, htrace x hx (Function.update α j τ), mul_zero]
    simp_rw [hj_term, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [← Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  rw [hconn_eq]
  simp_rw [neg_mul, Finset.sum_neg_distrib] at hd_zero
  linarith

/-- Vanishing divergence `D^a R_{abcd} = 0` of the Riemann curvature tensor on any 4D Einstein
pure-vacuum spacetime (`Ric(g) = 0`). -/
theorem vacuum_div_riemannLow4_zero
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    {x : Vec4} (hx : x ∈ U) (b c d : Fin 4) :
    ∑ e : Fin 4, ∑ a : Fin 4,
      (g x)⁻¹ e a * covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, d] = 0 := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd1 : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ 1 (fun y => riemannTensor04 g y γ) U :=
    fun γ => (contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)).of_le (by simp)
  -- Helper: `(2, 0)`-trace of `R` is `Ric = 0` on `U`
  have htrace_20 : ∀ y ∈ U, ∀ β : Fin 4 → Fin 4,
      ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * riemannTensor04 g y (Function.update (Function.update β 2 e) 0 a) = 0 := by
    intro y hy β
    have hu : IsUnit (g y).det := isUnit_iff_ne_zero.mpr (hdet y hy)
    have hGinv : ∀ s e : Fin 4,
        (∑ a : Fin 4, (g y)⁻¹ e a * g y a s) = if e = s then 1 else 0 := by
      intro s e
      have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g y) hu) e) s
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    have hupd : ∀ e a : Fin 4,
        riemannTensor04 g y (Function.update (Function.update β 2 e) 0 a) =
          riemannLow4 g y a (β 1) e (β 3) := by
      intro e a; unfold riemannTensor04; simp
    simp_rw [hupd]
    unfold riemannLow4
    have hrew :
        (∑ e : Fin 4, ∑ a : Fin 4, (g y)⁻¹ e a *
          ∑ σ : Fin 4, g y a σ * riemann4 g y σ (β 1) e (β 3)) =
        ∑ e : Fin 4, ∑ σ : Fin 4,
          (∑ a : Fin 4, (g y)⁻¹ e a * g y a σ) * riemann4 g y σ (β 1) e (β 3) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]; simp_rw [hGinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hg_vac.ricci_zero y hy (β 1) (β 3)
  -- Helper: `(3, 0)`-trace of `R` is `-Ric = 0` on `U`
  have htrace_30 : ∀ y ∈ U, ∀ β : Fin 4 → Fin 4,
      ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * riemannTensor04 g y (Function.update (Function.update β 3 e) 0 a) = 0 := by
    intro y hy β
    have h30_eq : ∀ e a : Fin 4,
        riemannTensor04 g y (Function.update (Function.update β 3 e) 0 a) =
          -riemannTensor04 g y (Function.update (Function.update ![0, β 1, 0, β 2] 2 e) 0 a) := by
      intro e a
      unfold riemannTensor04
      have hL : Function.update (Function.update β 3 e) 0 a = ![a, β 1, β 2, e] := by
        ext i; fin_cases i <;> simp
      have hR : Function.update (Function.update ![0, β 1, 0, β 2] 2 e) 0 a = ![a, β 1, e, β 2] := by
        ext i; fin_cases i <;> simp
      rw [hL, hR]
      exact riemannLow4_skew34 g y a (β 1) e (β 2)
    simp_rw [h30_eq, mul_neg, Finset.sum_neg_distrib]
    rw [htrace_20 y hy ![0, β 1, 0, β 2], neg_zero]
  -- Contract 2nd Bianchi `(D_e R)_{abcd} + (D_c R)_{abde} + (D_d R)_{abec} = 0` with `g^{ea}`
  have hB2 : ∀ e a : Fin 4,
      covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, d] =
        -covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, e] -
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, c] := by
    intro e a
    have h := riemannLow4_bianchi2 hg hx e a b c d
    linarith
  simp_rw [hB2, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have ht1 := covDeriv04_trace_zero_of_trace_zero hg hR_cd1 (by decide : (3 : Fin 4) ≠ 0)
    htrace_30 hx c ![0, b, d, 0]
  have ht2 := covDeriv04_trace_zero_of_trace_zero hg hR_cd1 (by decide : (2 : Fin 4) ≠ 0)
    htrace_20 hx d ![0, b, 0, c]
  have h1_eq : ∀ e a : Fin 4,
      Fin.cons c (Function.update (Function.update ![0, b, d, 0] 3 e) 0 a) = ![c, a, b, d, e] := by
    intro e a; ext i; fin_cases i <;> simp
  have h2_eq : ∀ e a : Fin 4,
      Fin.cons d (Function.update (Function.update ![0, b, 0, c] 2 e) 0 a) = ![d, a, b, e, c] := by
    intro e a; ext i; fin_cases i <;> simp
  simp_rw [h1_eq] at ht1
  simp_rw [h2_eq] at ht2
  rw [ht1, ht2]; ring

/-- Covariant wave equation `g^{fe} (D_f D_e R)_{abcd} = Q(R, R)_{abcd}` for the lowered Riemann
curvature tensor on any 4D Einstein pure-vacuum spacetime (`IK 2013` eq. `(2.19)`). -/
theorem vacuum_wave_riemannLow4
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    ∑ f : Fin 4, ∑ e : Fin 4,
      (g x)⁻¹ f e * covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, e, a, b, c, d] =
    ∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
      (∑ τ : Fin 4,
        (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
         riemann4 g x τ b f c * riemannLow4 g x a τ d e +
         riemann4 g x τ d f c * riemannLow4 g x a b τ e +
         riemann4 g x τ e f c * riemannLow4 g x a b d τ +
         riemann4 g x τ a f d * riemannLow4 g x τ b e c +
         riemann4 g x τ b f d * riemannLow4 g x a τ e c +
         riemann4 g x τ e f d * riemannLow4 g x a b τ c +
         riemann4 g x τ c f d * riemannLow4 g x a b e τ)) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y γ) U :=
    fun γ => contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)
  have hDR_cd : ∀ γ : Fin 5 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 4 (riemannTensor04 g) y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hR_cd
  -- Divergence of `R` on the 4th slot (`(D^e R)_{u v w e} = 0`) from `pair_symm` + `skew12` + `vacuum_div_riemannLow4_zero`
  have hdiv_slot4 : ∀ y ∈ U, ∀ β : Fin 5 → Fin 4,
      ∑ f : Fin 4, ∑ e : Fin 4,
        (g y)⁻¹ f e *
          covDeriv04 g 4 (riemannTensor04 g) y
            (Function.update (Function.update β 0 f) 4 e) = 0 := by
    intro y hy β
    -- Show `(D_f R)_{p q r e} = - (D_f R)_{e r p q}` on `U`
    have hDR_sym : ∀ f e : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) y
          (Function.update (Function.update β 0 f) 4 e) =
        -covDeriv04 g 4 (riemannTensor04 g) y ![f, e, β 3, β 1, β 2] := by
      intro f e
      have hL : Function.update (Function.update β 0 f) 4 e = Fin.cons f ![β 1, β 2, β 3, e] := by
        ext i; fin_cases i <;> simp
      have hR : (![f, e, β 3, β 1, β 2] : Fin 5 → Fin 4) = Fin.cons f ![e, β 3, β 1, β 2] := by
        ext i; fin_cases i <;> rfl
      rw [hL, hR, covDeriv04_cons, covDeriv04_cons]
      have hsym_pt : ∀ z ∈ U, ∀ p q r s : Fin 4,
          riemannLow4 g z p q r s = -riemannLow4 g z s r p q := by
        intro z hz p q r s
        have hp := riemannLow4_pair_symm hg hz p q r s
        have hs := riemannLow4_skew12 hg hz s r p q
        linarith
      have hev : (fun z => riemannTensor04 g z ![β 1, β 2, β 3, e]) =ᶠ[nhds y]
          (fun z => -riemannTensor04 g z ![e, β 3, β 1, β 2]) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact hsym_pt z hz (β 1) (β 2) (β 3) e
      rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_neg f, Fin.sum_univ_four, Fin.sum_univ_four]
      have hu0 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 0 τ = ![τ, q, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 1 τ = ![p, τ, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu2 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 2 τ = ![p, q, τ, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu3 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 3 τ = ![p, q, r, τ] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      simp only [Fin.sum_univ_four]
      dsimp
      have hr4 : ∀ z (p q r t : Fin 4), riemannTensor04 g z ![p, q, r, t] = riemannLow4 g z p q r t := fun _ _ _ _ _ => rfl
      simp_rw [hu0, hu1, hu2, hu3, hr4]
      have hs0 : ∀ τ : Fin 4, riemannLow4 g y τ (β 2) (β 3) e = -riemannLow4 g y e (β 3) τ (β 2) :=
        fun τ => hsym_pt y hy τ (β 2) (β 3) e
      have hs1 : ∀ τ : Fin 4, riemannLow4 g y (β 1) τ (β 3) e = -riemannLow4 g y e (β 3) (β 1) τ :=
        fun τ => hsym_pt y hy (β 1) τ (β 3) e
      have hs2 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) τ e = -riemannLow4 g y e τ (β 1) (β 2) :=
        fun τ => hsym_pt y hy (β 1) (β 2) τ e
      have hs3 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) (β 3) τ = -riemannLow4 g y τ (β 3) (β 1) (β 2) :=
        fun τ => hsym_pt y hy (β 1) (β 2) (β 3) τ
      simp_rw [hs0, hs1, hs2, hs3]
      ring
    simp_rw [hDR_sym, mul_neg, Finset.sum_neg_distrib]
    rw [vacuum_div_riemannLow4_zero hg_vac hy (β 3) (β 1) (β 2), neg_zero]
  -- Divergence of `R` on the 3rd slot (`(D^e R)_{u v e w} = 0`) from `skew34`
  have hdiv_slot3 : ∀ y ∈ U, ∀ β : Fin 5 → Fin 4,
      ∑ f : Fin 4, ∑ e : Fin 4,
        (g y)⁻¹ f e *
          covDeriv04 g 4 (riemannTensor04 g) y
            (Function.update (Function.update β 0 f) 3 e) = 0 := by
    intro y hy β
    have hDR_34 : ∀ f e : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) y
          (Function.update (Function.update β 0 f) 3 e) =
        -covDeriv04 g 4 (riemannTensor04 g) y
          (Function.update (Function.update ![0, β 1, β 2, β 4, 0] 0 f) 4 e) := by
      intro f e
      have hL : Function.update (Function.update β 0 f) 3 e = Fin.cons f ![β 1, β 2, e, β 4] := by
        ext i; fin_cases i <;> simp
      have hR : Function.update (Function.update ![0, β 1, β 2, β 4, 0] 0 f) 4 e =
          Fin.cons f ![β 1, β 2, β 4, e] := by
        ext i; fin_cases i <;> simp
      rw [hL, hR, covDeriv04_cons, covDeriv04_cons]
      have hev : (fun z => riemannTensor04 g z ![β 1, β 2, e, β 4]) =ᶠ[nhds y]
          (fun z => -riemannTensor04 g z ![β 1, β 2, β 4, e]) := by
        filter_upwards [hU.mem_nhds hy] with z _
        exact riemannLow4_skew34 g z (β 1) (β 2) (β 4) e
      rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_neg f, Fin.sum_univ_four, Fin.sum_univ_four]
      have hu0 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 0 τ = ![τ, q, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 1 τ = ![p, τ, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu2 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 2 τ = ![p, q, τ, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu3 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 3 τ = ![p, q, r, τ] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      simp only [Fin.sum_univ_four]
      dsimp
      have hr4 : ∀ z (p q r t : Fin 4), riemannTensor04 g z ![p, q, r, t] = riemannLow4 g z p q r t := fun _ _ _ _ _ => rfl
      simp_rw [hu0, hu1, hu2, hu3, hr4]
      have hs0 : ∀ τ : Fin 4, riemannLow4 g y τ (β 2) e (β 4) = -riemannLow4 g y τ (β 2) (β 4) e :=
        fun τ => riemannLow4_skew34 g y τ (β 2) (β 4) e
      have hs1 : ∀ τ : Fin 4, riemannLow4 g y (β 1) τ e (β 4) = -riemannLow4 g y (β 1) τ (β 4) e :=
        fun τ => riemannLow4_skew34 g y (β 1) τ (β 4) e
      have hs2 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) τ (β 4) = -riemannLow4 g y (β 1) (β 2) (β 4) τ :=
        fun τ => riemannLow4_skew34 g y (β 1) (β 2) (β 4) τ
      have hs3 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) e τ = -riemannLow4 g y (β 1) (β 2) τ e :=
        fun τ => riemannLow4_skew34 g y (β 1) (β 2) τ e
      simp_rw [hs0, hs1, hs2, hs3]
      ring
    simp_rw [hDR_34, mul_neg, Finset.sum_neg_distrib]
    rw [hdiv_slot4 y hy ![0, β 1, β 2, β 4, 0], neg_zero]
  -- Apply `D_f` to 2nd Bianchi `(D_e R)_{abcd} = - (D_c R)_{abde} - (D_d R)_{abec}` at `x`
  have hDD_B2 : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, e, a, b, c, d] =
        -covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, c, a, b, d, e] -
         covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, d, a, b, e, c] := by
    intro f e
    have hc1 : (![f, e, a, b, c, d] : Fin 6 → Fin 4) = Fin.cons f ![e, a, b, c, d] := by
      ext i; fin_cases i <;> rfl
    have hc2 : (![f, c, a, b, d, e] : Fin 6 → Fin 4) = Fin.cons f ![c, a, b, d, e] := by
      ext i; fin_cases i <;> rfl
    have hc3 : (![f, d, a, b, e, c] : Fin 6 → Fin 4) = Fin.cons f ![d, a, b, e, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, hc3, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hd_b2 :
        pderiv4 f (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![e, a, b, c, d]) x +
        pderiv4 f (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![c, a, b, d, e]) x +
        pderiv4 f (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![d, a, b, e, c]) x = 0 := by
      have hd1 : DifferentiableAt ℝ (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![e, a, b, c, d]) x :=
        (((hDR_cd ![e, a, b, c, d]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![c, a, b, d, e]) x :=
        (((hDR_cd ![c, a, b, d, e]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd3 : DifferentiableAt ℝ (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![d, a, b, e, c]) x :=
        (((hDR_cd ![d, a, b, e, c]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      rw [← pderiv4_add hd1 hd2 f, ← pderiv4_add (hd1.fun_add hd2) hd3 f]
      have hev : (fun y =>
          covDeriv04 g 4 (riemannTensor04 g) y ![e, a, b, c, d] +
          covDeriv04 g 4 (riemannTensor04 g) y ![c, a, b, d, e] +
          covDeriv04 g 4 (riemannTensor04 g) y ![d, a, b, e, c]) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact riemannLow4_bianchi2 hg hy e a b c d
      rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_const]
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    have hu0 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 0 τ = ![τ, q, r, s, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 1 τ = ![p, τ, r, s, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu2 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 2 τ = ![p, q, τ, s, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu3 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 3 τ = ![p, q, r, τ, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu4 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 4 τ = ![p, q, r, s, τ] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hidx0 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 0 = p := fun _ _ _ _ _ => rfl
    have hidx1 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 1 = q := fun _ _ _ _ _ => rfl
    have hidx2 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 2 = r := fun _ _ _ _ _ => rfl
    have hidx3 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 3 = s := fun _ _ _ _ _ => rfl
    have hidx4 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 4 = t := fun _ _ _ _ _ => rfl
    simp_rw [hidx0, hidx1, hidx2, hidx3, hidx4, hu0, hu1, hu2, hu3, hu4]
    have hb_0 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, c, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, τ] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, τ, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx τ a b c d
    have hb_1 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, τ, b, c, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, τ, b, d, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, τ, b, e, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e τ b c d
    have hb_2 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, a, τ, c, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, a, τ, d, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, a, τ, e, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e a τ c d
    have hb_3 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, τ, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, d, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, τ] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e a b τ d
    have hb_4 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, τ] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, τ, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, e, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e a b c τ
    have hs0 : ∑ τ : Fin 4, christoffel4 g x τ f e *
        (covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, c, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, τ] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, τ, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_0 τ, mul_zero]
    have hs1 : ∑ τ : Fin 4, christoffel4 g x τ f a *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, τ, b, c, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, τ, b, d, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, τ, b, e, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_1 τ, mul_zero]
    have hs2 : ∑ τ : Fin 4, christoffel4 g x τ f b *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, a, τ, c, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, a, τ, d, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, τ, e, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_2 τ, mul_zero]
    have hs3 : ∑ τ : Fin 4, christoffel4 g x τ f c *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, τ, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, d, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, τ]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_3 τ, mul_zero]
    have hs4 : ∑ τ : Fin 4, christoffel4 g x τ f d *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, τ] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, τ, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, e, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_4 τ, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib] at hs0 hs1 hs2 hs3 hs4
    linarith
  -- Commute `(D_f D_c)` and `(D_f D_d)` on `R` via `covDeriv04_comm` (`k = 4`)
  have hcomm_c : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, c, a, b, d, e] =
        covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![c, f, a, b, d, e] -
        ∑ τ : Fin 4,
          (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
           riemann4 g x τ b f c * riemannLow4 g x a τ d e +
           riemann4 g x τ d f c * riemannLow4 g x a b τ e +
           riemann4 g x τ e f c * riemannLow4 g x a b d τ) := by
    intro f e
    have hr := covDeriv04_comm hg (fun γ => (hR_cd γ).of_le (by simp)) hx f c ![a, b, d, e]
    have hc1 : Fin.cons f (Fin.cons c ![a, b, d, e]) = ![f, c, a, b, d, e] := by
      ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons c (Fin.cons f ![a, b, d, e]) = ![c, f, a, b, d, e] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_four] at hr
    have hu0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 0 τ) =
        riemannLow4 g x τ b d e := fun _ => rfl
    have hu1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 1 τ) =
        riemannLow4 g x a τ d e := fun _ => rfl
    have hu2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 2 τ) =
        riemannLow4 g x a b τ e := fun _ => rfl
    have hu3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 3 τ) =
        riemannLow4 g x a b d τ := fun _ => rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hr
    simp_rw [hu0, hu1, hu2, hu3] at hr
    dsimp at hr
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at hr
    rw [Fin.sum_univ_four]; linarith
  have hcomm_d : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, d, a, b, e, c] =
        covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![d, f, a, b, e, c] -
        ∑ τ : Fin 4,
          (riemann4 g x τ a f d * riemannLow4 g x τ b e c +
           riemann4 g x τ b f d * riemannLow4 g x a τ e c +
           riemann4 g x τ e f d * riemannLow4 g x a b τ c +
           riemann4 g x τ c f d * riemannLow4 g x a b e τ) := by
    intro f e
    have hr := covDeriv04_comm hg (fun γ => (hR_cd γ).of_le (by simp)) hx f d ![a, b, e, c]
    have hc1 : Fin.cons f (Fin.cons d ![a, b, e, c]) = ![f, d, a, b, e, c] := by
      ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons d (Fin.cons f ![a, b, e, c]) = ![d, f, a, b, e, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_four] at hr
    have hu0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 0 τ) =
        riemannLow4 g x τ b e c := fun _ => rfl
    have hu1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 1 τ) =
        riemannLow4 g x a τ e c := fun _ => rfl
    have hu2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 2 τ) =
        riemannLow4 g x a b τ c := fun _ => rfl
    have hu3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 3 τ) =
        riemannLow4 g x a b e τ := fun _ => rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hr
    simp_rw [hu0, hu1, hu2, hu3] at hr
    dsimp at hr
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at hr
    rw [Fin.sum_univ_four]; linarith
  -- Vanishing of `∑_{f, e} g^{fe} (D_c D_f R)_{abde}` and `∑_{f, e} g^{fe} (D_d D_f R)_{abec}`
  have htr_c := covDeriv04_trace_zero_of_trace_zero hg
    (fun γ => (hDR_cd γ).of_le (by simp)) (by decide : (0 : Fin 5) ≠ 4)
    hdiv_slot4 hx c ![0, a, b, d, 0]
  have htr_d := covDeriv04_trace_zero_of_trace_zero hg
    (fun γ => (hDR_cd γ).of_le (by simp)) (by decide : (0 : Fin 5) ≠ 3)
    hdiv_slot3 hx d ![0, a, b, 0, c]
  have hc_idx : ∀ f e : Fin 4,
      Fin.cons c (Function.update (Function.update ![0, a, b, d, 0] 0 f) 4 e) =
        ![c, f, a, b, d, e] := by
    intro f e; ext i; fin_cases i <;> simp
  have hd_idx : ∀ f e : Fin 4,
      Fin.cons d (Function.update (Function.update ![0, a, b, 0, c] 0 f) 3 e) =
        ![d, f, a, b, e, c] := by
    intro f e; ext i; fin_cases i <;> simp
  simp_rw [hc_idx] at htr_c
  simp_rw [hd_idx] at htr_d
  simp_rw [hDD_B2, hcomm_c, hcomm_d]
  have hsplit_sum :
      (∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
        (-(covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![c, f, a, b, d, e] -
            ∑ τ : Fin 4,
              (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
               riemann4 g x τ b f c * riemannLow4 g x a τ d e +
               riemann4 g x τ d f c * riemannLow4 g x a b τ e +
               riemann4 g x τ e f c * riemannLow4 g x a b d τ)) -
         (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![d, f, a, b, e, c] -
            ∑ τ : Fin 4,
              (riemann4 g x τ a f d * riemannLow4 g x τ b e c +
               riemann4 g x τ b f d * riemannLow4 g x a τ e c +
               riemann4 g x τ e f d * riemannLow4 g x a b τ c +
               riemann4 g x τ c f d * riemannLow4 g x a b e τ)))) =
      -(∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
          covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![c, f, a, b, d, e]) -
       (∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
          covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![d, f, a, b, e, c]) +
       (∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
          ∑ τ : Fin 4,
            (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
             riemann4 g x τ b f c * riemannLow4 g x a τ d e +
             riemann4 g x τ d f c * riemannLow4 g x a b τ e +
             riemann4 g x τ e f c * riemannLow4 g x a b d τ +
             riemann4 g x τ a f d * riemannLow4 g x τ b e c +
             riemann4 g x τ b f d * riemannLow4 g x a τ e c +
             riemann4 g x τ e f d * riemannLow4 g x a b τ c +
             riemann4 g x τ c f d * riemannLow4 g x a b e τ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsum_add :
        (∑ τ : Fin 4,
          (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
           riemann4 g x τ b f c * riemannLow4 g x a τ d e +
           riemann4 g x τ d f c * riemannLow4 g x a b τ e +
           riemann4 g x τ e f c * riemannLow4 g x a b d τ +
           riemann4 g x τ a f d * riemannLow4 g x τ b e c +
           riemann4 g x τ b f d * riemannLow4 g x a τ e c +
           riemann4 g x τ e f d * riemannLow4 g x a b τ c +
           riemann4 g x τ c f d * riemannLow4 g x a b e τ)) =
        (∑ τ : Fin 4,
          (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
           riemann4 g x τ b f c * riemannLow4 g x a τ d e +
           riemann4 g x τ d f c * riemannLow4 g x a b τ e +
           riemann4 g x τ e f c * riemannLow4 g x a b d τ)) +
        (∑ τ : Fin 4,
          (riemann4 g x τ a f d * riemannLow4 g x τ b e c +
           riemann4 g x τ b f d * riemannLow4 g x a τ e c +
           riemann4 g x τ e f d * riemannLow4 g x a b τ c +
           riemann4 g x τ c f d * riemannLow4 g x a b e τ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [hsum_add]; ring
  rw [hsplit_sum, htr_c, htr_d]
  ring

/-! #### Time-independence preservation, schematic smooth linear combinations `ℳ(...)`, and Lemma 2.6 -/

/-- Partial derivatives preserve `T = ∂₀`-invariance on open stationary cylinders. -/
private lemma time_indep_pderiv4
    {W : Set Vec3} (hW : IsOpen W) {φ : Vec4 → ℝ}
    (hφ_cd : ContDiffOn ℝ 1 φ (stationaryCylinder4 W))
    (hφ_time : ∀ q ∈ W, ∀ t : ℝ, φ (spacetimePoint4 t q) = φ (spacetimePoint4 0 q))
    (μ : Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ, pderiv4 μ φ (spacetimePoint4 t q) = pderiv4 μ φ (spacetimePoint4 0 q) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  intro q hq t
  refine pderiv4_spacetimePoint4_eq_of_time_indep hW ?_ hφ_time hq t μ
  intro q' hq'
  exact (hφ_cd.contDiffAt (hUW.mem_nhds (by simpa [stationaryCylinder4] using hq'))).differentiableAt
    one_ne_zero

/-- Covariant differentiation `covDeriv04` preserves `T = ∂₀`-invariance on stationary cylinders. -/
private lemma covDeriv04_time_indep
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {k : ℕ} {V : Tensor04 k}
    (hV_cd : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 1 (fun x => V x α) (stationaryCylinder4 W))
    (hV_time : ∀ α : Fin k → Fin 4, ∀ q ∈ W, ∀ t : ℝ,
      V (spacetimePoint4 t q) α = V (spacetimePoint4 0 q) α)
    (idx : Fin (k + 1) → Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ,
      covDeriv04 g k V (spacetimePoint4 t q) idx =
        covDeriv04 g k V (spacetimePoint4 0 q) idx := by
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  intro q hq t
  have hcons : idx = Fin.cons (idx 0) (fun j : Fin k => idx j.succ) := by
    ext m; refine Fin.cases ?_ ?_ m <;> simp
  rw [hcons, covDeriv04_cons, covDeriv04_cons]
  rw [time_indep_pderiv4 hW (hV_cd _) (hV_time _) (idx 0) q hq t]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [hchris_time q (hW_sub hq) t, hV_time _ q hq t]

/-- Lie differentiation `lieDeriv04` along a `T`-invariant `C¹` vector field `X` preserves
`T = ∂₀`-invariance on stationary cylinders. -/
private lemma lieDeriv04_time_indep
    {W : Set Vec3} (hW : IsOpen W)
    {X : VecField4}
    (hX_cd : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun x => X x μ) (stationaryCylinder4 W))
    (hX_time : ∀ q ∈ W, ∀ t : ℝ, X (spacetimePoint4 t q) = X (spacetimePoint4 0 q))
    {k : ℕ} {V : Tensor04 k}
    (hV_cd : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 1 (fun x => V x α) (stationaryCylinder4 W))
    (hV_time : ∀ α : Fin k → Fin 4, ∀ q ∈ W, ∀ t : ℝ,
      V (spacetimePoint4 t q) α = V (spacetimePoint4 0 q) α)
    (α : Fin k → Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ,
      lieDeriv04 X k V (spacetimePoint4 t q) α =
        lieDeriv04 X k V (spacetimePoint4 0 q) α := by
  intro q hq t
  unfold lieDeriv04
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [congr_fun (hX_time q hq t) σ, time_indep_pderiv4 hW (hV_cd α) (hV_time α) σ q hq t]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [time_indep_pderiv4 hW (hX_cd ρ) (fun q' hq' τ => congr_fun (hX_time q' hq' τ) ρ)
      (α j) q hq t, hV_time _ q hq t]

/-- Schematic smooth linear combination `φ ∈ ℳ(fs)` on `U ⊆ ℝ⁴` (Ionescu–Klainerman,
`J. Amer. Math. Soc.` 26 (2013), Definition 2.5, eq. `(2.7)`): `φ(x) = ∑_m c_m(x) fs_m(x)` for all
`x ∈ U` with `C^∞` coefficient functions `c_m` on `U`. -/
def IsSmoothLinCombOn (U : Set Vec4) {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (φ : Vec4 → ℝ) : Prop :=
  ∃ c : ι → Vec4 → ℝ,
    (∀ m : ι, ContDiffOn ℝ (⊤ : ℕ∞) (c m) U) ∧
    ∀ x ∈ U, φ x = ∑ m : ι, c m x * fs m x

private lemma IsSmoothLinCombOn.zero {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) : IsSmoothLinCombOn U fs (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ => by simp⟩

private lemma IsSmoothLinCombOn.basis {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (m₀ : ι) : IsSmoothLinCombOn U fs (fs m₀) := by
  classical
  refine ⟨fun m _ => if m = m₀ then 1 else 0, fun _ => contDiffOn_const, fun x _ => ?_⟩
  simp

private lemma IsSmoothLinCombOn.congr {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (heq : ∀ x ∈ U, ψ x = φ x) :
    IsSmoothLinCombOn U fs ψ := by
  rcases hφ with ⟨c, hc, hval⟩
  exact ⟨c, hc, fun x hx => (heq x hx).trans (hval x hx)⟩

private lemma IsSmoothLinCombOn.add {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x + ψ x) := by
  rcases hφ with ⟨c₁, hc₁, hv₁⟩
  rcases hψ with ⟨c₂, hc₂, hv₂⟩
  refine ⟨fun m x => c₁ m x + c₂ m x, fun m => (hc₁ m).add (hc₂ m), fun x hx => ?_⟩
  dsimp only; rw [hv₁ x hx, hv₂ x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsSmoothLinCombOn.neg {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => -φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => -c m x, fun m => (hc m).neg, fun x hx => ?_⟩
  dsimp only; rw [hv x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsSmoothLinCombOn.sub {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

private lemma IsSmoothLinCombOn.smul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {a φ : Vec4 → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => a x * φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => a x * c m x, fun m => ha.mul (hc m), fun x hx => ?_⟩
  dsimp only; rw [hv x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsSmoothLinCombOn.mul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ a : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) :
    IsSmoothLinCombOn U fs (fun x => φ x * a x) :=
  (hφ.smul_smooth ha).congr fun _ _ => mul_comm _ _

private lemma IsSmoothLinCombOn.sum {U : Set Vec4} {ι κ : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} (S : Finset κ) {Φ : κ → Vec4 → ℝ}
    (hΦ : ∀ k ∈ S, IsSmoothLinCombOn U fs (Φ k)) :
    IsSmoothLinCombOn U fs (fun x => ∑ k ∈ S, Φ k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothLinCombOn.zero fs
  | @insert k₀ S hk₀ ih =>
    have h1 := hΦ k₀ (Finset.mem_insert_self k₀ S)
    have h2 := ih (fun k hk => hΦ k (Finset.mem_insert_of_mem hk))
    refine (h1.add h2).congr fun x _ => ?_
    rw [Finset.sum_insert hk₀]

private lemma IsSmoothLinCombOn.map_basis {U : Set Vec4} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {fs : ι₁ → Vec4 → ℝ} {gs : ι₂ → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hfg : ∀ m : ι₁, IsSmoothLinCombOn U gs (fs m))
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U gs φ := by
  rcases hφ with ⟨c, hc, hv⟩
  refine (IsSmoothLinCombOn.sum Finset.univ (Φ := fun m x => c m x * fs m x)
    fun m _ => (hfg m).smul_smooth (hc m)).congr fun x hx => hv x hx

/-- Differentiating `φ ∈ ℳ(fs)` puts `∂_γ φ` into `ℳ(fs, ∂fs)`. -/
private lemma IsSmoothLinCombOn.pderiv4_jet {U : Set Vec4} (hU : IsOpen U)
    {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ}
    (hfs_diff : ∀ m : ι, DifferentiableOn ℝ (fs m) U)
    {φ : Vec4 → ℝ} (hφ : IsSmoothLinCombOn U fs φ) (γ : Fin 4) :
    IsSmoothLinCombOn U
      (fun p : ι × Option (Fin 4) =>
        match p.2 with
        | none => fs p.1
        | some μ => pderiv4 μ (fs p.1))
      (pderiv4 γ φ) := by
  let gs : ι × Option (Fin 4) → Vec4 → ℝ := fun p =>
    match p.2 with
    | none => fs p.1
    | some μ => pderiv4 μ (fs p.1)
  rcases hφ with ⟨c, hc, hv⟩
  have hterm : ∀ m : ι, IsSmoothLinCombOn U gs (fun x =>
      pderiv4 γ (c m) x * fs m x + c m x * pderiv4 γ (fs m) x) := by
    intro m
    have h1 : IsSmoothLinCombOn U gs (fun x => pderiv4 γ (c m) x * fs m x) :=
      (IsSmoothLinCombOn.basis gs (m, none)).smul_smooth
        (contDiffOn_pderiv4_top γ hU (hc m))
    have h2 : IsSmoothLinCombOn U gs (fun x => c m x * pderiv4 γ (fs m) x) :=
      (IsSmoothLinCombOn.basis gs (m, some γ)).smul_smooth (hc m)
    exact h1.add h2
  refine (IsSmoothLinCombOn.sum Finset.univ (fun m _ => hterm m)).congr fun x hx => ?_
  have hev : φ =ᶠ[nhds x] (fun y => ∑ m : ι, c m y * fs m y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hv y hy
  have hc_d : ∀ m : ι, DifferentiableAt ℝ (c m) x := fun m =>
    (((hc m).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf_d : ∀ m : ι, DifferentiableAt ℝ (fs m) x := fun m =>
    (hfs_diff m).differentiableAt (hU.mem_nhds hx)
  rw [pderiv4_eq_of_eventuallyEq hev γ,
      pderiv4_sum Finset.univ (fun m _ => (hc_d m).fun_mul (hf_d m)) γ]
  exact Finset.sum_congr rfl fun m _ => pderiv4_mul (hc_d m) (hf_d m) γ

/-- Differentiating a transport relation `L(φ) ∈ ℳ(fs)` once with `∂_γ` yields
`L(∂_γ φ) = ∂_γ(L(φ)) - ∑_ρ (∂_γ L^ρ)(∂_ρ φ) ∈ ℳ(fs, ∂fs, ∂φ)`. -/
private lemma dirDeriv4_pderiv4_comm_vecField
    {U : Set Vec4} (hU : IsOpen U) {L : VecField4} {φ : Vec4 → ℝ}
    (hL_cd : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y ρ) U)
    (hφ_cd : ContDiffOn ℝ 2 φ U)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 4) :
    dirDeriv4 (pderiv4 γ φ) x (L x) =
      pderiv4 γ (fun y => dirDeriv4 φ y (L y)) x -
        ∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x := by
  unfold dirDeriv4
  have hL_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => L y ρ) x := fun ρ =>
    (((hL_cd ρ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ_cd.contDiffAt (hU.mem_nhds hx)
  have hdφ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 ρ φ) x := fun ρ =>
    (contDiffAt_pderiv4 ρ hφ2 (n := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun ρ _ => (hL_d ρ).fun_mul (hdφ_d ρ)) γ]
  have hexp : (∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ * pderiv4 ρ φ y) x) =
      (∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x) +
      (∑ ρ : Fin 4, L x ρ * pderiv4 ρ (pderiv4 γ φ) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hL_d ρ) (hdφ_d ρ) γ, pderiv4_comm γ ρ hφ2]
  linarith

/-- Uniform `L^∞` coefficient bound on any compact subset `K ⊆ U` for `φ ∈ IsSmoothLinCombOn U fs`:
`|φ(x)| ≤ C * ∑_m |fs_m(x)|` for all `x ∈ K`. -/
private lemma IsSmoothLinCombOn.abs_le_on_compact
    {U K : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : IsSmoothLinCombOn U fs φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |φ x| ≤ C * ∑ m : ι, |fs m x| := by
  rcases hφ with ⟨c, hc, hv⟩
  by_cases hKne : K.Nonempty
  · let C_fn : Vec4 → ℝ := fun x => ∑ m : ι, |c m x|
    have hC_cont : ContinuousOn C_fn K :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        ((hc m).continuousOn.mono hKU).abs
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK.exists_isMaxOn hKne hC_cont
    refine ⟨max 0 (C_fn x_max), le_max_left _ _, fun x hx => ?_⟩
    rw [hv x (hKU hx)]
    calc
      |∑ m : ι, c m x * fs m x|
          ≤ ∑ m : ι, |c m x * fs m x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : ι, |c m x| * |fs m x| :=
          Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m : ι, max 0 (C_fn x_max) * |fs m x| := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hm_le : |c m x| ≤ C_fn x :=
            Finset.single_le_sum (fun m' _ => abs_nonneg (c m' x)) (Finset.mem_univ m)
          exact le_trans (le_trans hm_le (hx_max hx)) (le_max_right _ _)
      _ = max 0 (C_fn x_max) * ∑ m : ι, |fs m x| := (Finset.mul_sum _ _ _).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩

/-- Covariant directional derivative identity for the contraction `∑_β L^β v_β` of a `C¹` vector
field `L` with a `C¹` `(0, 1)` tensor `v`. -/
private lemma dirDeriv4_contract_vec_tensor1
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {v : Tensor04 1}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hv : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ 1 (fun y => v y γ) U)
    {x : Vec4} (hx : x ∈ U) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * v y ![β]) x (L x) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * v x ![β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 1 v x ![μ, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => L y β) x := fun β =>
    ((hL β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hv_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => v y ![β]) x := fun β =>
    ((hv ![β]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  unfold dirDeriv4 covDerivVec4 covDerivAlongVec4
  have hd_sum : ∀ μ : Fin 4,
      pderiv4 μ (fun y => ∑ β : Fin 4, L y β * v y ![β]) x =
        ∑ β : Fin 4, (pderiv4 μ (fun y => L y β) x * v x ![β] +
          L x β * pderiv4 μ (fun y => v y ![β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => (hL_d β).fun_mul (hv_d β)) μ]
    exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_d β) (hv_d β) μ
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 1 v x ![μ, β] =
        pderiv4 μ (fun y => v y ![β]) x -
          ∑ τ : Fin 4, christoffel4 g x τ μ β * v x ![τ] := by
    intro μ β
    have hc : (![μ, β] : Fin 2 → Fin 4) = Fin.cons μ ![β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]
  simp_rw [hd_sum, hcov]
  simp only [Fin.sum_univ_four]; ring

/-- Covariant directional derivative identity for the contraction `u_α(y) = ∑_β L^β(y) T_{αβ}(y)`
of a `C¹` vector field `L` with a `C¹` `(0, 2)` tensor `T`. -/
private lemma dirDeriv4_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {T : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hT : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x (L x) -
      ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
        (∑ β : Fin 4, L x β * T x ![τ, β]) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * T x ![α, β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 T x ![μ, α, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => L y β) x := fun β =>
    ((hL β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hT_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => T y ![p, q]) x := fun p q =>
    ((hT ![p, q]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  unfold dirDeriv4 covDerivVec4 covDerivAlongVec4
  have hd_sum : ∀ μ : Fin 4,
      pderiv4 μ (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x =
        ∑ β : Fin 4, (pderiv4 μ (fun y => L y β) x * T x ![α, β] +
          L x β * pderiv4 μ (fun y => T y ![α, β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => (hL_d β).fun_mul (hT_d α β)) μ]
    exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_d β) (hT_d α β) μ
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 2 T x ![μ, α, β] =
        pderiv4 μ (fun y => T y ![α, β]) x -
          ∑ τ : Fin 4, (christoffel4 g x τ μ α * T x ![τ, β] +
            christoffel4 g x τ μ β * T x ![α, τ]) := by
    intro μ β
    have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
  simp_rw [hd_sum, hcov]
  simp only [Fin.sum_univ_four]; ring

/-- Covariant Leibniz rule for `∂_α (∑_{μ, β} L^μ L^β S_{μβ})`. -/
private lemma pderiv4_double_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {S : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hS : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
      ∑ μ : Fin 4, ∑ β : Fin 4,
        (covDerivVecSlot4 g L x μ α * L x β * S x ![μ, β] +
         L x μ * covDerivVecSlot4 g L x β α * S x ![μ, β] +
         L x μ * L x β * covDeriv04 g 2 S x ![α, μ, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => L y μ) x := fun μ =>
    ((hL μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hS_d : ∀ μ β : Fin 4, DifferentiableAt ℝ (fun y => S y ![μ, β]) x := fun μ β =>
    ((hS ![μ, β]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun β _ =>
      ((hL_d μ).fun_mul (hL_d β)).fun_mul (hS_d μ β)) α]
  have hinner : ∀ μ : Fin 4,
      pderiv4 α (fun y => ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
        ∑ β : Fin 4,
          ((pderiv4 α (fun y => L y μ) x * L x β + L x μ * pderiv4 α (fun y => L y β) x) *
              S x ![μ, β] +
           L x μ * L x β * pderiv4 α (fun y => S y ![μ, β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => ((hL_d μ).fun_mul (hL_d β)).fun_mul (hS_d μ β)) α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul ((hL_d μ).fun_mul (hL_d β)) (hS_d μ β) α,
        pderiv4_mul (hL_d μ) (hL_d β) α]
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 2 S x ![α, μ, β] =
        pderiv4 α (fun y => S y ![μ, β]) x -
          ∑ τ : Fin 4, (christoffel4 g x τ α μ * S x ![τ, β] +
            christoffel4 g x τ α β * S x ![μ, τ]) := by
    intro μ β
    have hc : (![α, μ, β] : Fin 3 → Fin 4) = Fin.cons α ![μ, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![μ, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![μ, β] : Fin 2 → Fin 4) 1 τ = ![μ, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
  simp_rw [hinner, hcov]
  unfold covDerivVecSlot4
  simp only [Fin.sum_univ_four]; ring

/-- **Ionescu–Klainerman Lemma 2.6** (`J. Amer. Math. Soc.` 26 (2013), eqs. `(2.8)`, `(2.10)`,
`(2.11)`): along the `T`-invariant transverse geodesic flowbox `W_loc`, the Jacobi extension
`Z_ext` and auxiliary skew 2-form `ω_skew` satisfy
`L^α L^β (D_α Z_ext)_β = 0`, `L^β π_{αβ} = 0`, and `L^β ω_skew_{αβ} = 0` everywhere on
`stationaryCylinder4 W_loc`. -/
private lemma ik_lemma_2_6_orthogonality
    {W_amb V_f W_neg W_loc : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_time : ∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q))
    (hZ_time : ∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hω_time : ∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
      ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β)
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x)
    (hω_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew x α β = 0)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (htransport_zero : ∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
      (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
      (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
        u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
      (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin m, u i x = 0) →
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
        dirDeriv4 (u i) x (L x) = ∑ j : Fin m, A x i j * u j x) →
      ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0) :
    (∀ x ∈ stationaryCylinder4 W_loc,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDerivCovec4 g Z_ext x α β = 0) ∧
    (∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0) ∧
    (∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * ω_skew x α β = 0) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hU_amb : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hU_Vf : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  obtain ⟨hg_time, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  -- Vanishing of `π = lieDerivMetric4 Z_ext g` on `{x ∈ U_loc | f x < f p₀}`
  have hπ_sub_zero : ∀ x ∈ U_loc, f x < f p₀ → ∀ α β : Fin 4,
      lieDerivMetric4 Z_ext g x α β = 0 := by
    intro x hx hfx α β
    have hq_Vf : spatialProj4 x ∈ V_f := hW_loc_sub hx
    have hf_cont_x : ContinuousAt f x :=
      hf_cd.continuousOn.continuousAt
        (hU_Vf.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))
    have hev_sub : Z_ext =ᶠ[nhds x] Z_neg := by
      filter_upwards [hU_loc.mem_nhds hx,
        hf_cont_x.preimage_mem_nhds (isOpen_Iio.mem_nhds hfx)] with z hz1 hz2
      exact hZ_agree z hz1 hz2
    have hx_Wneg : x ∈ stationaryCylinder4 W_neg := by
      have hf0_lt : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0_lt
    have hdZ : ∀ μ ρ : Fin 4,
        pderiv4 μ (fun y => Z_ext y ρ) x = pderiv4 μ (fun y => Z_neg y ρ) x :=
      fun μ ρ => pderiv4_eq_of_eventuallyEq (hev_sub.fun_comp (fun v : Vec4 => v ρ)) μ
    unfold lieDerivMetric4
    simp_rw [hZ_agree x hx hfx, hdZ]
    exact hZ_kill.killing x hx_Wneg α β
  -- `Z_cov` as a `(0, 1)` tensor, its `covDeriv04` identifications, smoothness, and `T`-invariance
  let Z_cov : Tensor04 1 := fun y idx => covectorLower4 g Z_ext y (idx 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U_loc := by
    intro γ; dsimp [Z_cov]; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => (hg_loc.smooth (γ 0) μ).mul (hZ_cd μ)
  have hZ_cov_time : ∀ γ : Fin 1 → Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      Z_cov (spacetimePoint4 t q) γ = Z_cov (spacetimePoint4 0 q) γ := by
    intro γ q hq t; dsimp [Z_cov]; unfold covectorLower4
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hg_time q (hW_loc_amb hq) t, congr_fun (hZ_time q hq t) μ]
  have hDZ_cd : ∀ γ : Fin 2 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 Z_cov y γ) U_loc :=
    contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hZ_cov_cd
  have hDZ_time : ∀ γ : Fin 2 → Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      covDeriv04 g 1 Z_cov (spacetimePoint4 t q) γ =
        covDeriv04 g 1 Z_cov (spacetimePoint4 0 q) γ :=
    covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
      (fun γ => (hZ_cov_cd γ).of_le (by simp)) hZ_cov_time
  have hDZ_eq : ∀ y : Vec4, ∀ α β : Fin 4,
      covDeriv04 g 1 Z_cov y ![α, β] = covDerivCovec4 g Z_ext y α β := by
    intro y α β
    have hc : (![α, β] : Fin 2 → Fin 4) = Fin.cons α ![β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDDZ_eq : ∀ y : Vec4, ∀ μ α β : Fin 4,
      covDeriv04 g 2 (covDeriv04 g 1 Z_cov) y ![μ, α, β] = covDeriv2Covec4 g Z_ext y μ α β := by
    intro y μ α β
    have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, hDZ_eq, ← Finset.sum_add_distrib]; rfl
  have hπ_eq_DZ : ∀ x ∈ U_loc, ∀ α β : Fin 4,
      lieDerivMetric4 Z_ext g x α β =
        covDeriv04 g 1 Z_cov x ![α, β] + covDeriv04 g 1 Z_cov x ![β, α] := by
    intro x hx α β
    rw [hDZ_eq, hDZ_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg_loc
      (fun μ => (hZ_cd μ).of_le (by simp)) hx α β).symm
  -- Step 1 (`(2.11)`): `V_scal(x) = ∑_{α, β} L^α L^β (D_α Z)_β = 0` on `U_loc`
  let w_cov : Tensor04 1 := fun y idx =>
    ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![idx 0, β]
  have hw_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => w_cov y γ) U_loc := by
    intro γ; dsimp [w_cov]
    exact ContDiffOn.sum fun β _ => (hL_cd β).mul (hDZ_cd ![γ 0, β])
  let V_scal : Vec4 → ℝ := fun y => ∑ α : Fin 4, L y α * w_cov y ![α]
  have hV_scal_eq : ∀ y : Vec4,
      V_scal y = ∑ α : Fin 4, ∑ β : Fin 4, L y α * L y β * covDerivCovec4 g Z_ext y α β := by
    intro y; dsimp [V_scal, w_cov]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [hDZ_eq]; ring
  have hV_scal_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_scal U_loc :=
    ContDiffOn.sum fun α _ => (hL_cd α).mul (hw_cov_cd ![α])
  have hV_scal_time : ∀ q ∈ W_loc, ∀ t : ℝ,
      V_scal (spacetimePoint4 t q) = V_scal (spacetimePoint4 0 q) := by
    intro q hq t; dsimp [V_scal, w_cov]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [congr_fun (hL_time q hq t) α]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [congr_fun (hL_time q hq t) β, hDZ_time ![α, β] q hq t]
  have hV_scal_sub : ∀ x ∈ U_loc, f x < f p₀ → V_scal x = 0 := by
    intro x hx hfx
    have h2 : 2 * V_scal x =
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β := by
      simp_rw [hπ_eq_DZ x hx, hDZ_eq]
      rw [hV_scal_eq]
      simp only [Fin.sum_univ_four]; ring
    have hsum0 : ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β = 0 :=
      Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by
        rw [hπ_sub_zero x hx hfx α β, mul_zero]
    linarith
  have hV_scal_ode : ∀ x ∈ U_loc, dirDeriv4 V_scal x (L x) = 0 := by
    intro x hx
    have h1 := dirDeriv4_contract_vec_tensor1 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hw_cov_cd γ).of_le (by simp)) hx
    change dirDeriv4 V_scal x (L x) = _ at h1
    rw [h1]
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * w_cov x ![β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add]
    have h2 : (∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
        ∑ α : Fin 4, L x α *
          ((∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β]) +
           (∑ μ : Fin 4, ∑ β : Fin 4,
              L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β])) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hα := dirDeriv4_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp))
        (fun γ => (hDZ_cd γ).of_le (by simp)) hx α
      have hcov_w : (∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α]) =
          dirDeriv4 (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x (L x) -
            ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
              (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
        unfold dirDeriv4
        have hcw : ∀ μ : Fin 4, covDeriv04 g 1 w_cov x ![μ, α] =
            pderiv4 μ (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x -
              ∑ τ : Fin 4, christoffel4 g x τ μ α *
                (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
          intro μ
          have hc : (![μ, α] : Fin 2 → Fin 4) = Fin.cons μ ![α] := by ext i; fin_cases i <;> rfl
          rw [hc, covDeriv04_cons, Fin.sum_univ_one]
          have hu : ∀ τ : Fin 4, Function.update (![α] : Fin 1 → Fin 4) 0 τ = ![τ] := by
            intro τ; ext i; fin_cases i; simp
          simp_rw [Matrix.cons_val_zero, hu]; rfl
        simp_rw [hcw]; simp only [Fin.sum_univ_four]; ring
      have hmul : (∑ μ : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
          L x α * ∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α] := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hmul, hcov_w, hα]
    rw [h2]
    have hgeod2 : ∀ α : Fin 4,
        ∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β] = 0 :=
      fun α => Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    simp_rw [hgeod2, zero_add, hDDZ_eq]
    have hswap : (∑ α : Fin 4, L x α *
        ∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x μ α β) =
        ∑ β : Fin 4, L x β *
          ∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv2Covec4 g Z_ext x μ α β := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap]
    simp_rw [hZ_jacobi x hx]
    have hpull : (∑ β : Fin 4, L x β * ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
        L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        ∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ := by
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
    rw [hpull]
    have hsw : (∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
        L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        -(∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [riemannLow4_skew12 hg_loc hx β α μ ρ]; ring
    linarith
  have hV_scal_zero : ∀ x ∈ U_loc, V_scal x = 0 := by
    intro x hx
    exact htransport_zero 1 (fun _ => V_scal) (fun _ _ _ => 0)
      (fun _ => hV_scal_cd.differentiableOn (by simp))
      (fun _ => hV_scal_time)
      (fun _ _ => continuousOn_const)
      (fun y hy hfy _ => hV_scal_sub y hy hfy)
      (fun y hy _ => by simp [hV_scal_ode y hy])
      x hx 0
  have h11 : ∀ x ∈ U_loc,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDerivCovec4 g Z_ext x α β = 0 := by
    intro x hx; rw [← hV_scal_eq]; exact hV_scal_zero x hx
  -- Step 2 (`(2.8)`): `v_α(x) = ∑_β L^β π_{αβ}(x) = 0` on `U_loc`
  let π_T : Tensor04 2 := fun y idx => lieDerivMetric4 Z_ext g y (idx 0) (idx 1)
  have hπ_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => π_T y γ) U_loc := by
    intro γ
    refine ((hDZ_cd ![γ 0, γ 1]).add (hDZ_cd ![γ 1, γ 0])).congr fun y hy => ?_
    exact hπ_eq_DZ y hy (γ 0) (γ 1)
  have hπ_T_time : ∀ γ : Fin 2 → Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      π_T (spacetimePoint4 t q) γ = π_T (spacetimePoint4 0 q) γ := by
    intro γ q hq t
    have hqt : spacetimePoint4 t q ∈ U_loc := by simpa [U_loc, stationaryCylinder4] using hq
    have hq0 : spacetimePoint4 0 q ∈ U_loc := by simpa [U_loc, stationaryCylinder4] using hq
    dsimp [π_T]
    rw [hπ_eq_DZ _ hqt, hπ_eq_DZ _ hq0, hDZ_time ![γ 0, γ 1] q hq t, hDZ_time ![γ 1, γ 0] q hq t]
  let v_vec : Fin 4 → Vec4 → ℝ := fun α y => ∑ β : Fin 4, L y β * π_T y ![α, β]
  have hv_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (v_vec α) U_loc := fun α =>
    ContDiffOn.sum fun β _ => (hL_cd β).mul (hπ_T_cd ![α, β])
  have hv_time : ∀ α : Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      v_vec α (spacetimePoint4 t q) = v_vec α (spacetimePoint4 0 q) := by
    intro α q hq t; dsimp [v_vec]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [congr_fun (hL_time q hq t) β, hπ_T_time ![α, β] q hq t]
  let A_v : Vec4 → Fin 4 → Fin 4 → ℝ := fun x α τ =>
    (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) - covDerivVecSlot4 g L x τ α
  have hA_v_cont : ∀ α τ : Fin 4, ContinuousOn (fun x => A_v x α τ) U_loc := by
    intro α τ; dsimp [A_v]; unfold covDerivVecSlot4
    refine ContDiffOn.continuousOn (𝕜 := ℝ) (n := (⊤ : ℕ∞)) ?_
    refine (ContDiffOn.sum fun μ _ => (hL_cd μ).mul
      (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ μ α)).sub ?_
    exact (contDiffOn_pderiv4_top α hU_loc (hL_cd τ)).add
      (ContDiffOn.sum fun σ _ =>
        (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ α σ).mul (hL_cd σ))
  have hv_ode : ∀ x ∈ U_loc, ∀ α : Fin 4,
      dirDeriv4 (v_vec α) x (L x) = ∑ τ : Fin 4, A_v x α τ * v_vec τ x := by
    intro x hx α
    have hdir := dirDeriv4_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hπ_T_cd γ).of_le (by simp)) hx α
    change dirDeriv4 (v_vec α) x (L x) - _ = _ at hdir
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * π_T x ![α, β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add] at hdir
    -- Differentiate `V_scal = 0` on `U_loc` with `∂_α`
    have hdV0 : pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
        L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
          L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        simpa [hDZ_eq] using h11 y hy
      rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_const]
    rw [pderiv4_double_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hDZ_cd γ).of_le (by simp)) hx α] at hdV0
    have hDα_DZ :
        (∑ μ : Fin 4, ∑ β : Fin 4,
          L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      dsimp [v_vec, π_T]
      simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four] at hdV0 ⊢
      linarith
    -- Express `covDeriv04 g 2 π_T x ![μ, α, β]` as `(D_μ D_α Z)_β + (D_μ D_β Z)_α`
    have hDπ_split : ∀ μ β : Fin 4,
        covDeriv04 g 2 π_T x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] +
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, β, α] := by
      intro μ β
      have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
      have hc' : (![μ, β, α] : Fin 3 → Fin 4) = Fin.cons μ ![β, α] := by ext i; fin_cases i <;> rfl
      rw [hc, covDeriv04_cons, covDeriv04_cons, hc', covDeriv04_cons]
      have hev : (fun y => π_T y ![α, β]) =ᶠ[nhds x]
          (fun y => covDeriv04 g 1 Z_cov y ![α, β] + covDeriv04 g 1 Z_cov y ![β, α]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact hπ_eq_DZ y hy α β
      have hd1 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![α, β]) x :=
        (((hDZ_cd ![α, β]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![β, α]) x :=
        (((hDZ_cd ![β, α]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_add hd1 hd2 μ,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hu0 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 0 τ = ![τ, q] := by
        intro p q τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 1 τ = ![p, τ] := by
        intro p q τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [hu0, hu1]
      dsimp [π_T]
      simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four]; ring
    -- Apply `covDeriv04_comm` (`k = 1`) to `(D_μ D_α Z)_β - (D_α D_μ Z)_β`
    have hcomm_Z : ∀ μ β : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β] -
            ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
      intro μ β
      have hr := covDeriv04_comm hg_loc (fun γ => (hZ_cov_cd γ).of_le (by simp)) hx μ α ![β]
      have hc1 : Fin.cons μ (Fin.cons α ![β]) = ![μ, α, β] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons α (Fin.cons μ ![β]) = ![α, μ, β] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
        intro τ; ext i; fin_cases i; simp
      simp_rw [Matrix.cons_val_zero, hu] at hr
      have hlow : (∑ τ : Fin 4, riemann4 g x τ β μ α * Z_cov x ![τ]) =
          ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
        dsimp [Z_cov]; unfold covectorLower4 riemannLow4
        have hgs : ∀ τ ρ : Fin 4, g x τ ρ = g x ρ τ := fun τ ρ => by
          have := congr_fun (congr_fun (hg_loc.lorentzian x hx).symm ρ) τ
          simpa [Matrix.transpose_apply] using this
        simp only [Fin.sum_univ_four]
        simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
        ring
      rw [hlow] at hr; linarith
    have hDπ_sum :
        (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 π_T x ![μ, α, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      simp_rw [hDπ_split, hcomm_Z, hDDZ_eq]
      have hjac := hZ_jacobi x hx α
      have hR_cancel :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) = 0 := by
        have hsplit_c :
            (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α)) =
            -(∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) +
             (∑ μ : Fin 4, ∑ β : Fin 4,
                L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α) := by
          rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hm : L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α) =
              L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α -
                (L x μ * L x β) * ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by ring
          rw [hm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun ρ _ => by ring
        rw [hsplit_c, hjac]
        have hsw_R :
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) =
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x α β μ ρ * Z_ext x ρ) := by
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun ρ _ => ?_
          rw [← riemannLow4_pair_symm hg_loc hx ρ μ β α,
              riemannLow4_skew12 hg_loc hx α β ρ μ, riemannLow4_skew34 g x α β μ ρ]
          ring
        rw [hsw_R]; ring
      have hsplit2 :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            (covDeriv2Covec4 g Z_ext x α μ β -
              ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ +
              covDeriv2Covec4 g Z_ext x μ β α)) =
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x α μ β) +
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => by ring
      simp_rw [hDDZ_eq] at hDα_DZ
      rw [hsplit2, hDα_DZ, hR_cancel, add_zero]
    rw [hDπ_sum] at hdir
    dsimp [A_v, v_vec] at hdir ⊢
    simp only [Fin.sum_univ_four] at hdir ⊢
    linarith
  have hv_zero : ∀ x ∈ U_loc, ∀ α : Fin 4, v_vec α x = 0 :=
    htransport_zero 4 v_vec A_v
      (fun α => (hv_cd α).differentiableOn (by simp))
      hv_time hA_v_cont
      (fun y hy hfy α => Finset.sum_eq_zero fun β _ => by
        dsimp [π_T]; rw [hπ_sub_zero y hy hfy α β, mul_zero])
      hv_ode
  -- Step 3 (`(2.10)` second part): `w_α(x) = ∑_β L^β ω_skew_{αβ}(x) = 0` on `U_loc`
  let ω_T : Tensor04 2 := fun y idx => ω_skew y (idx 0) (idx 1)
  have hω_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_T y γ) U_loc :=
    fun γ => hω_cd (γ 0) (γ 1)
  let w_vec : Fin 4 → Vec4 → ℝ := fun α y => ∑ β : Fin 4, L y β * ω_T y ![α, β]
  have hw_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (w_vec α) U_loc := fun α =>
    ContDiffOn.sum fun β _ => (hL_cd β).mul (hω_T_cd ![α, β])
  have hw_time : ∀ α : Fin 4, ∀ q ∈ W_loc, ∀ t : ℝ,
      w_vec α (spacetimePoint4 t q) = w_vec α (spacetimePoint4 0 q) := by
    intro α q hq t; dsimp [w_vec, ω_T]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [congr_fun (hL_time q hq t) β, hω_time q hq t α β]
  let A_w : Vec4 → Fin 4 → Fin 4 → ℝ := fun x α τ =>
    ∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α
  have hA_w_cont : ∀ α τ : Fin 4, ContinuousOn (fun x => A_w x α τ) U_loc := by
    intro α τ; dsimp [A_w]
    exact (ContDiffOn.sum fun μ _ => (hL_cd μ).mul
      (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ μ α)).continuousOn
  have hw_ode : ∀ x ∈ U_loc, ∀ α : Fin 4,
      dirDeriv4 (w_vec α) x (L x) = ∑ τ : Fin 4, A_w x α τ * w_vec τ x := by
    intro x hx α
    have hdir := dirDeriv4_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hω_T_cd γ).of_le (by simp)) hx α
    change dirDeriv4 (w_vec α) x (L x) - _ = _ at hdir
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * ω_T x ![α, β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add] at hdir
    have hDL_ω : (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 ω_T x ![μ, α, β]) = 0 := by
      have hcov_ω : ∀ β : Fin 4,
          (∑ μ : Fin 4, L x μ * covDeriv04 g 2 ω_T x ![μ, α, β]) =
            covDerivSym2Along4 g (L x) ω_skew x α β := by
        intro β; unfold covDerivSym2Along4
        have hc : ∀ μ : Fin 4, covDeriv04 g 2 ω_T x ![μ, α, β] =
            pderiv4 μ (fun y => ω_skew y α β) x -
              ∑ τ : Fin 4, (christoffel4 g x τ μ α * ω_skew x τ β +
                christoffel4 g x τ μ β * ω_skew x α τ) := by
          intro μ
          have hcons : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by
            ext i; fin_cases i <;> rfl
          rw [hcons, covDeriv04_cons, Fin.sum_univ_two]
          have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
            intro τ; ext i; fin_cases i <;> simp
          have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
            intro τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
        simp_rw [hc]; simp only [Fin.sum_univ_four]; ring
      have hpull : (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 ω_T x ![μ, α, β]) =
          ∑ β : Fin 4, L x β * (∑ μ : Fin 4, L x μ * covDeriv04 g 2 ω_T x ![μ, α, β]) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hpull]
      simp_rw [hcov_ω, hω_transport x hx α]
      have hgeod_slot : ∀ ρ : Fin 4, ∑ β : Fin 4, L x β * covDerivVecSlot4 g L x ρ β = 0 := by
        intro ρ
        have hg0 := congr_fun (hL_geod x hx) ρ
        simp only [Pi.zero_apply] at hg0
        unfold covDerivVec4 covDerivAlongVec4 at hg0
        unfold covDerivVecSlot4
        rw [← hg0]; simp only [Fin.sum_univ_four]; ring
      have hπ_sym : ∀ ρ β : Fin 4,
          lieDerivMetric4 Z_ext g x β ρ = lieDerivMetric4 Z_ext g x ρ β := by
        intro ρ β; rw [hπ_eq_DZ x hx, hπ_eq_DZ x hx]; ring
      have hv_ρ : ∀ ρ : Fin 4, ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x ρ β = 0 :=
        fun ρ => hv_zero x hx ρ
      have hrew : (∑ β : Fin 4, L x β *
          ∑ ρ : Fin 4,
            (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
             lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α)) =
          (∑ ρ : Fin 4, lieDerivMetric4 Z_ext g x α ρ *
            (∑ β : Fin 4, L x β * covDerivVecSlot4 g L x ρ β)) -
          (∑ ρ : Fin 4, (∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x ρ β) *
            covDerivVecSlot4 g L x ρ α) := by
        simp only [Fin.sum_univ_four]
        simp_rw [hπ_sym 0 1, hπ_sym 0 2, hπ_sym 0 3, hπ_sym 1 2, hπ_sym 1 3, hπ_sym 2 3]
        ring
      rw [hrew]
      simp_rw [hgeod_slot, hv_ρ]; simp
    rw [hDL_ω] at hdir
    dsimp [A_w, w_vec] at hdir ⊢
    linarith
  have hw_zero : ∀ x ∈ U_loc, ∀ α : Fin 4, w_vec α x = 0 :=
    htransport_zero 4 w_vec A_w
      (fun α => (hw_cd α).differentiableOn (by simp))
      hw_time hA_w_cont
      (fun y hy hfy α => Finset.sum_eq_zero fun β _ => by
        dsimp [ω_T]; rw [hω_agree y hy hfy α β, mul_zero])
      hw_ode
  exact ⟨h11, hv_zero, hw_zero⟩

/-! #### Definitions of `π, B, Ḃ, P, W`, covariant Lie/trace identities, and Ionescu–Klainerman Lemma 2.8 -/

/-- Deformation tensor `π^{(Z)}_{αβ} = (ℒ_Z g)_{αβ}` as a `Tensor04 2`. -/
def ikPi4 (g : Sym2Field4) (Z : VecField4) : Tensor04 2 :=
  fun x idx => lieDerivMetric4 Z g x (idx 0) (idx 1)

/-- Modified deformation 2-tensor `B_{αβ} = ½ (π_{αβ} + ω_{αβ})` (Ionescu–Klainerman 2013, Def. 2.3). -/
def ikB4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 2 :=
  fun x idx => (1 / 2 : ℝ) * (lieDerivMetric4 Z g x (idx 0) (idx 1) + ω_skew x (idx 0) (idx 1))

/-- Geodesic directional derivative `Ḃ_{αβ} = L^ρ (D_ρ B)_{αβ}` (Ionescu–Klainerman 2013, Def. 2.3). -/
def ikBdot4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 2 :=
  fun x idx => ∑ ρ : Fin 4, L x ρ * covDeriv04 g 2 (ikB4 g Z ω_skew) x (Fin.cons ρ idx)

/-- Auxiliary 3-tensor `P_{αβμ} = (D_α π)_{βμ} - (D_β π)_{αμ} - (D_μ ω)_{αβ}`
(Ionescu–Klainerman 2013, Def. 2.3). -/
def ikP4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 3 :=
  fun x idx =>
    covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons (idx 0) ![idx 1, idx 2]) -
    covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons (idx 1) ![idx 0, idx 2]) -
    covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons (idx 2) ![idx 0, idx 1])

/-- Tensorial action `(B ⊙ R)_{αβγδ} = B_α^λ R_{λβγδ} + B_β^λ R_{αλγδ} + B_γ^λ R_{αβλδ} + B_δ^λ R_{αβγλ}`
where `B_u^λ = ∑_σ g^{σλ} B_{uσ}` (Ionescu–Klainerman 2013, §2.1). -/
def boxProdR4 (g : Sym2Field4) (B : Tensor04 2) : Tensor04 4 :=
  fun x idx =>
    ∑ σ : Fin 4, ∑ τ : Fin 4, (g x)⁻¹ σ τ *
      (B x ![idx 0, σ] * riemannLow4 g x τ (idx 1) (idx 2) (idx 3) +
       B x ![idx 1, σ] * riemannLow4 g x (idx 0) τ (idx 2) (idx 3) +
       B x ![idx 2, σ] * riemannLow4 g x (idx 0) (idx 1) τ (idx 3) +
       B x ![idx 3, σ] * riemannLow4 g x (idx 0) (idx 1) (idx 2) τ)

/-- Modified curvature Lie derivative `W = ℒ_Z R - B ⊙ R` (Ionescu–Klainerman 2013, Prop. 2.1 & Def. 2.3). -/
def ikW4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4) : Tensor04 4 :=
  fun x idx => lieDeriv04 Z 4 (riemannTensor04 g) x idx - boxProdR4 g (ikB4 g Z ω_skew) x idx

/-- Recovery of `π` and `ω_skew` from `B = ½(π + ω_skew)` when `g` is symmetric and `ω_skew` is skew. -/
private lemma ikPi4_and_omega_from_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    lieDerivMetric4 Z g x α β = ikB4 g Z ω_skew x ![α, β] + ikB4 g Z ω_skew x ![β, α] ∧
    ω_skew x α β = ikB4 g Z ω_skew x ![α, β] - ikB4 g Z ω_skew x ![β, α] := by
  have hπ_sym : lieDerivMetric4 Z g x β α = lieDerivMetric4 Z g x α β := by
    unfold lieDerivMetric4
    have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
      simpa [Matrix.transpose_apply] using this
    have hdg : pderiv4 0 (fun y => g y β α) x = pderiv4 0 (fun y => g y α β) x ∧
        pderiv4 1 (fun y => g y β α) x = pderiv4 1 (fun y => g y α β) x ∧
        pderiv4 2 (fun y => g y β α) x = pderiv4 2 (fun y => g y α β) x ∧
        pderiv4 3 (fun y => g y β α) x = pderiv4 3 (fun y => g y α β) x := by
      have hev : (fun y => g y β α) =ᶠ[nhds x] (fun y => g y α β) := by
        filter_upwards [hg.open_domain.mem_nhds hx] with y hy
        have := congr_fun (congr_fun (hg.lorentzian y hy).symm α) β
        simpa [Matrix.transpose_apply] using this
      exact ⟨pderiv4_eq_of_eventuallyEq hev 0, pderiv4_eq_of_eventuallyEq hev 1,
             pderiv4_eq_of_eventuallyEq hev 2, pderiv4_eq_of_eventuallyEq hev 3⟩
    simp only [Fin.sum_univ_four]
    rw [hdg.1, hdg.2.1, hdg.2.2.1, hdg.2.2.2]
    simp_rw [hgs 0, hgs 1, hgs 2, hgs 3]
    ring
  have hω := hω_skew x hx α β
  unfold ikB4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> linarith

/-- Key algebraic cancellation `Γ^{(Z)}_{αβμ} - (D_β B)_{αμ} = ½ P_{αμβ}` of Ionescu–Klainerman
(`J. Amer. Math. Soc.` 26 (2013), Lemmas 2.4 & 2.8). -/
private lemma deformConnLow4_sub_covDeriv_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    {x : Vec4} (hx : x ∈ U) (α β μ : Fin 4) :
    deformConnLow4 g Z x α β μ - covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] =
      (1 / 2 : ℝ) * ikP4 g Z ω_skew x ![α, μ, β] := by
  have hU := hg.open_domain
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    have h1 : ∀ u v : Fin 4, ContDiffOn ℝ 1 (fun y => g y u v) U :=
      fun u v => (hg.smooth u v).of_le (by simp)
    have hdZ1 : ∀ u ρ : Fin 4, ContDiffOn ℝ 1 (pderiv4 u (fun y => Z y ρ)) U :=
      fun u ρ => (contDiffOn_pderiv4_top u hU (hZ ρ)).of_le (by simp)
    have hdg1 : ∀ u : Fin 4, ContDiffOn ℝ 1 (pderiv4 u (fun y => g y p q)) U :=
      fun u => (contDiffOn_pderiv4_top u hU (hg.smooth p q)).of_le (by simp)
    exact ((ContDiffOn.sum fun ρ _ => ((hZ ρ).of_le (by simp)).mul (hdg1 ρ)).add
      (ContDiffOn.sum fun ρ _ => (h1 ρ q).mul (hdZ1 p ρ))).add
      (ContDiffOn.sum fun ρ _ => (h1 p ρ).mul (hdZ1 q ρ))
  -- Direct symmetry of `D_u π_{p, q} = D_u π_{q, p}`
  have hDπ_sym : ∀ u p q : Fin 4,
      covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![p, q]) =
        covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![q, p]) := by
    intro u p q
    rw [covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => ikPi4 g Z y ![p, q]) =ᶠ[nhds x] (fun y => ikPi4 g Z y ![q, p]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      dsimp [ikPi4]
      have h1 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hy p q
      have h2 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hy q p
      linarith
    rw [pderiv4_eq_of_eventuallyEq hev u, Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 0 τ = ![τ, s] := by
      intro r s τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 1 τ = ![r, τ] := by
      intro r s τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    have hpt : ∀ r s : Fin 4, ikPi4 g Z x ![r, s] = ikPi4 g Z x ![s, r] := by
      intro r s; dsimp [ikPi4]
      have h1 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hx r s
      have h2 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hx s r
      linarith
    have hs1 : ∑ τ : Fin 4, christoffel4 g x τ u p * ikPi4 g Z x ![τ, q] =
        ∑ τ : Fin 4, christoffel4 g x τ u p * ikPi4 g Z x ![q, τ] :=
      Finset.sum_congr rfl fun τ _ => by rw [hpt τ q]
    have hs2 : ∑ τ : Fin 4, christoffel4 g x τ u q * ikPi4 g Z x ![p, τ] =
        ∑ τ : Fin 4, christoffel4 g x τ u q * ikPi4 g Z x ![τ, p] :=
      Finset.sum_congr rfl fun τ _ => by rw [hpt p τ]
    linarith
  -- Linearity `covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] = ½ (D_β π_{αμ} + D_β ω_{αμ})`
  have hDB : covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] =
      (1 / 2 : ℝ) * (covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ]) +
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons β ![α, μ])) := by
    have hc : (![β, α, μ] : Fin 3 → Fin 4) = Fin.cons β ![α, μ] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hd_π : DifferentiableAt ℝ (fun y => lieDerivMetric4 Z g y α μ) x :=
      ((hπ_cd α μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hd_ω : DifferentiableAt ℝ (fun y => ω_skew y α μ) x :=
      (((hω α μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd_B : pderiv4 β (fun y => ikB4 g Z ω_skew y ![α, μ]) x =
        (1 / 2 : ℝ) * (pderiv4 β (fun y => ikPi4 g Z y ![α, μ]) x +
          pderiv4 β (fun y => ω_skew y α μ) x) := by
      change pderiv4 β (fun y => (1 / 2 : ℝ) * (lieDerivMetric4 Z g y α μ + ω_skew y α μ)) x = _
      rw [pderiv4_mul (differentiableAt_const _) (hd_π.fun_add hd_ω) β,
          pderiv4_const, zero_mul, zero_add, pderiv4_add hd_π hd_ω β]
      rfl
    rw [hd_B, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold ikB4 ikPi4
    simp only [Fin.sum_univ_four]; dsimp; ring
  unfold deformConnLow4 ikP4
  change (1 / 2 : ℝ) *
      (covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons α ![β, μ]) +
       covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ]) -
       covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons μ ![α, β])) -
    covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  dsimp
  rw [hDB, hDπ_sym α β μ, hDπ_sym μ α β]
  ring

/-- Covariant expression for `lieDeriv04`:
`(ℒ_Z V)_α = ∑_σ Z^σ (D_σ V)_α + ∑_j ∑_ρ (D_{α_j} Z)^ρ V_{α[j ↦ ρ]}`. -/
private lemma lieDeriv04_eq_covDeriv04
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {k : ℕ} {V : Tensor04 k}
    {x : Vec4} (hx : x ∈ U) (α : Fin k → Fin 4) :
    lieDeriv04 Z k V x α =
      (∑ σ : Fin 4, Z x σ * covDeriv04 g k V x (Fin.cons σ α)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ (α j) * V x (Function.update α j ρ)) := by
  unfold lieDeriv04 covDerivVecSlot4
  simp_rw [covDeriv04_cons]
  have hcs : ∀ ρ σ u : Fin 4, christoffel4 g x ρ u σ = christoffel4 g x ρ σ u :=
    fun ρ σ u => christoffel4_symm_on hg.open_domain
      (fun z hz => (hg.lorentzian z hz).symm) hx ρ u σ
  have hcancel :
      (∑ σ : Fin 4, Z x σ *
        ∑ j : Fin k, ∑ ρ : Fin 4, christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ)) =
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (∑ σ : Fin 4, christoffel4 g x ρ (α j) σ * Z x σ) * V x (Function.update α j ρ)) := by
    trans (∑ j : Fin k, ∑ σ : Fin 4, ∑ ρ : Fin 4,
      Z x σ * (christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ)))
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by rw [hcs ρ σ (α j)]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib]
  rw [hcancel]; ring

/-- Metric compatibility `(D_u Z)^ρ = ∑_σ g^{ρσ} (D_u Z♭)_σ`. -/
private lemma covDerivVecSlot4_eq_raise_covDerivCovec4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U)
    {x : Vec4} (hx : x ∈ U) (ρ u : Fin 4) :
    covDerivVecSlot4 g Z x ρ u =
      ∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x u σ := by
  have hU := hg.open_domain
  have hu_det : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hZ_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => Z y μ) x := fun μ =>
    ((hZ μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hcov : ∀ σ : Fin 4,
      covDerivCovec4 g Z x u σ =
        ∑ μ : Fin 4, g x σ μ * covDerivVecSlot4 g Z x μ u := by
    intro σ
    unfold covDerivCovec4 covectorLower4 covDerivVecSlot4
    rw [pderiv4_sum Finset.univ (fun μ _ => (hg_d σ μ).fun_mul (hZ_d μ)) u]
    have hexp : (∑ μ : Fin 4, pderiv4 u (fun y => g y σ μ * Z y μ) x) =
        ∑ μ : Fin 4, (pderiv4 u (fun y => g y σ μ) x * Z x μ +
          g x σ μ * pderiv4 u (fun y => Z y μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hg_d σ μ) (hZ_d μ) u
    rw [hexp]
    simp_rw [pderiv4_metric_eq_christoffel_sum hg hx u σ]
    simp only [Fin.sum_univ_four]; ring
  have hinv : ∀ μ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * g x σ μ) = if ρ = μ then 1 else 0 := by
    intro μ
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu_det) ρ) μ
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  symm
  trans (∑ μ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * g x σ μ) * covDerivVecSlot4 g Z x μ u)
  · trans (∑ σ : Fin 4, ∑ μ : Fin 4, (g x)⁻¹ ρ σ * (g x σ μ * covDerivVecSlot4 g Z x μ u))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hcov σ, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
  · simp_rw [hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Trace `tr_{01}(T)_α(y) = ∑_{p, q} g^{pq}(y) T_{p, q, α}(y)` on the first two slots of a
`(0, k + 2)` tensor `T`. -/
private def trace014 (g : Sym2Field4) (k : ℕ) (T : Tensor04 (k + 2)) : Tensor04 k :=
  fun y α => ∑ p : Fin 4, ∑ q : Fin 4, (g y)⁻¹ p q * T y (Fin.cons p (Fin.cons q α))

/-- Covariant differentiation commutes with `trace014` (`D_w (g^{pq} T_{p, q, α}) = g^{pq} (D_w T)_{p, q, α}`). -/
private lemma covDeriv04_trace014
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {k : ℕ} {T : Tensor04 (k + 2)}
    (hT : ∀ γ : Fin (k + 2) → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (w : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (trace014 g k T) x (Fin.cons w α) =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons w (Fin.cons p (Fin.cons q α))) := by
  have hU := hg.open_domain
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hgi_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) x :=
    fun p q => differentiableAt_matrix_inv_entry4 hg_d hu p q
  have hT_d : ∀ γ : Fin (k + 2) → Fin 4, DifferentiableAt ℝ (fun z => T z γ) x :=
    fun γ => ((hT γ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [covDeriv04_cons]
  unfold trace014
  rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      (hgi_d p q).fun_mul (hT_d _)) w]
  have hexp_p :
      (∑ p : Fin 4, pderiv4 w (fun y => ∑ q : Fin 4,
        (g y)⁻¹ p q * T y (Fin.cons p (Fin.cons q α))) x) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 w (fun y => (g y)⁻¹ p q) x * T x (Fin.cons p (Fin.cons q α))) +
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv4_sum Finset.univ (fun q _ => (hgi_d p q).fun_mul (hT_d _)) w,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => pderiv4_mul (hgi_d p q) (hT_d _) w
  rw [hexp_p]
  simp_rw [pderiv4_inv_metric_eq_christoffel_sum hg hx w]
  have hrhs_cov :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons w (Fin.cons p (Fin.cons q α)))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x -
            ∑ j : Fin (k + 2), ∑ τ : Fin 4,
              christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
                T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [covDeriv04_cons]
  rw [hrhs_cov]
  have hrhs_split : ∀ p q : Fin 4,
      (∑ j : Fin (k + 2), ∑ τ : Fin 4,
        christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
          T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ)) =
      (∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
      (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))) +
      (∑ j : Fin k, ∑ τ : Fin 4,
        christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) := by
    intro p q
    rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_succ (n := k)]
    have hu0 : ∀ τ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) 0 τ =
          (Fin.cons τ (Fin.cons q α) : Fin (k + 2) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hu1 : ∀ τ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) (0 : Fin (k + 1)).succ τ =
          (Fin.cons p (Fin.cons τ α) : Fin (k + 2) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · simp
        · intro i
          have hne : i.succ.succ ≠ (0 : Fin (k + 1)).succ :=
            Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have hus : ∀ (j : Fin k) (τ : Fin 4),
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j.succ.succ τ =
          (Fin.cons p (Fin.cons q (Function.update α j τ)) : Fin (k + 2) → Fin 4) := by
      intro j τ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero j).symm),
              Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs1 : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            have hs2 : i.succ.succ ≠ j.succ.succ := Fin.succ_inj.not.mpr hs1
            simp [hij, hs2]
    try simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hu0, hu1, hus]
    ring
  have hrhs_cov2 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x -
            ∑ j : Fin (k + 2), ∑ τ : Fin 4,
              christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
                T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
           (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))))) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ w (α j) *
              T x (Fin.cons p (Fin.cons q (Function.update α j τ))))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hrhs_split p q]; ring
  rw [hrhs_cov2]
  have h1 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        -(∑ τ : Fin 4, (christoffel4 g x p w τ * (g x)⁻¹ τ q +
            christoffel4 g x q w τ * (g x)⁻¹ p τ)) *
          T x (Fin.cons p (Fin.cons q α))) =
      -(∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ((∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
           (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))))) := by
    simp only [Fin.sum_univ_four]; ring
  have h2 :
      (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ w (α j) *
        ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) := by
    trans (∑ p : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4, ∑ q : Fin 4,
      (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
        T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
    · trans (∑ j : Fin k, ∑ p : Fin 4, ∑ τ : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans (∑ τ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
        (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
      · trans (∑ j : Fin k, ∑ q : Fin 4, ∑ τ : Fin 4,
          (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun q _ => by simp_rw [Finset.mul_sum]
  rw [h2]
  linarith

/-- Commutator of `lieDeriv04` with `trace014`:
`ℒ_Z (g^{pq} T_{p, q, α}) = g^{pq} (ℒ_Z T)_{p, q, α} - g^{pq} g^{ρσ} π^{(Z)}_{pσ} T_{ρ, q, α}`. -/
private lemma lieDeriv04_trace014
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U)
    {k : ℕ} {T : Tensor04 (k + 2)}
    (hT : ∀ γ : Fin (k + 2) → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin k → Fin 4) :
    lieDeriv04 Z k (trace014 g k T) x α =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * lieDeriv04 Z (k + 2) T x (Fin.cons p (Fin.cons q α))) -
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (g x)⁻¹ p q * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x p σ *
          T x (Fin.cons ρ (Fin.cons q α))) := by
  rw [lieDeriv04_eq_covDeriv04 hg hx α]
  simp_rw [covDeriv04_trace014 hg hT hx _ α]
  have hlie_pq :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * lieDeriv04 Z (k + 2) T x (Fin.cons p (Fin.cons q α))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
             covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
               T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [lieDeriv04_eq_covDeriv04 hg hx (Fin.cons p (Fin.cons q α))]
  rw [hlie_pq]
  unfold trace014
  have hexp_rhs : ∀ p q : Fin 4,
      (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
          T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)) =
      (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
      (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    intro p q
    rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_succ (n := k)]
    have hu0 : ∀ ρ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) 0 ρ =
          (Fin.cons ρ (Fin.cons q α) : Fin (k + 2) → Fin 4) := by
      intro ρ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hu1 : ∀ ρ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) (0 : Fin (k + 1)).succ ρ =
          (Fin.cons p (Fin.cons ρ α) : Fin (k + 2) → Fin 4) := by
      intro ρ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · simp
        · intro i
          have hne : i.succ.succ ≠ (0 : Fin (k + 1)).succ :=
            Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have hus : ∀ (j : Fin k) (ρ : Fin 4),
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j.succ.succ ρ =
          (Fin.cons p (Fin.cons q (Function.update α j ρ)) : Fin (k + 2) → Fin 4) := by
      intro j ρ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero j).symm),
              Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs1 : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            have hs2 : i.succ.succ ≠ j.succ.succ := Fin.succ_inj.not.mpr hs1
            simp [hij, hs2]
    try simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hu0, hu1, hus]
    ring
  have hlie_pq2 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
             covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
               T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
            (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
            (∑ j : Fin k, ∑ ρ : Fin 4,
              covDerivVecSlot4 g Z x ρ (α j) *
                T x (Fin.cons p (Fin.cons q (Function.update α j ρ))))))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hexp_rhs p q]
  rw [hlie_pq2]
  have hZ_pull :
      (∑ σ : Fin 4, Z x σ * ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun σ _ => by ring
  have hj_pull :
      (∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
        ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    trans (∑ p : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4, ∑ q : Fin 4,
      (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
        T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
    · trans (∑ j : Fin k, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
      · trans (∑ j : Fin k, ∑ q : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun q _ => by simp_rw [Finset.mul_sum]
  have his : ∀ u v : Fin 4, (g x)⁻¹ u v = (g x)⁻¹ v u := fun u v => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) v) u
    simpa [Matrix.transpose_apply] using this
  have hπ_comb :
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
         (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))))) =
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (g x)⁻¹ p q * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x p σ *
          T x (Fin.cons ρ (Fin.cons q α))) := by
    simp_rw [covDerivVecSlot4_eq_raise_covDerivCovec4 hg hZ hx,
             ← covDerivCovec4_add_swap_eq_lieDerivMetric4 hg hZ hx]
    have hsw2 :
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x q σ) *
            T x (Fin.cons p (Fin.cons ρ α))) =
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ p q * (g x)⁻¹ ρ σ * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α))) := by
      -- Rename `(p, q, ρ, σ) ↦ (ρ, σ, q, p)` using `g⁻¹` symmetry
      trans (∑ ρ : Fin 4, ∑ q : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4,
        (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
          T x (Fin.cons ρ (Fin.cons q α)))
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        trans (∑ σ : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
          (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α)))
        · refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        · rw [Finset.sum_comm]
      · trans (∑ q : Fin 4, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α)))
        · trans (∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4,
            (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
              T x (Fin.cons ρ (Fin.cons q α)))
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun q _ => ?_
            trans (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ σ : Fin 4,
              (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
                T x (Fin.cons ρ (Fin.cons q α)))
            · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            · exact Finset.sum_comm
        · trans (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
              T x (Fin.cons ρ (Fin.cons q α)))
          · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
                rw [his q p]; ring
      -- Wait: outer two on RHS are `∑ p, ∑ q`, whereas `rw [Finset.sum_comm]` on `∑ ρ, ∑ q` gave `∑ q, ∑ ρ`, then `∑ q, ∑ p, ∑ ρ, ∑ σ`; one more `Finset.sum_comm` swaps `q` and `p`!
    -- Even cleaner: prove `hπ_comb` directly by `Fin.sum_univ_four` on `(p, q, ρ, σ)`? Wait: 4^4 = 256 terms might take 5s, whereas two `Finset.sum_comm`s take 0ms! Let's finish the outer swap cleanly:
    have h1 :
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x p σ) *
            T x (Fin.cons ρ (Fin.cons q α))) =
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ p q * (g x)⁻¹ ρ σ * covDerivCovec4 g Z x p σ *
            T x (Fin.cons ρ (Fin.cons q α))) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, hsw2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hZ_pull, hj_pull]
  have hrhs_expand :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
            (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
            (∑ j : Fin k, ∑ ρ : Fin 4,
              covDerivVecSlot4 g Z x ρ (α j) *
                T x (Fin.cons p (Fin.cons q (Function.update α j ρ))))))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
         (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))))) +
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hrhs_expand, hπ_comb]; ring

/-! #### Unified scalar jet basis `(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)` and Ionescu–Klainerman Lemma 2.8 -/

/-- Index type for the `256` scalar wave components `W_{abcd}`. -/
abbrev ikWaveIdx4 : Type := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Scalar wave family `G_i(x) = W_{abcd}(x)`. -/
def ikWaveField4 (g : Sym2Field4) (Z : VecField4) (ω_skew : Sym2Field4)
    (i : ikWaveIdx4) : Vec4 → ℝ :=
  fun x => ikW4 g Z ω_skew x ![i.1, i.2.1, i.2.2.1, i.2.2.2]

/-- Index type for the `96` base transport components `(B_{ab}, Ḃ_{ab}, P_{abc})`. -/
abbrev ikBaseTransIdx4 : Type :=
  (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)

/-- Base transport scalar family `(B, Ḃ, P)`. -/
def ikBaseTransField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) :
    ikBaseTransIdx4 → Vec4 → ℝ
  | Sum.inl (a, b) => fun x => ikB4 g Z ω_skew x ![a, b]
  | Sum.inr (Sum.inl (a, b)) => fun x => ikBdot4 g L Z ω_skew x ![a, b]
  | Sum.inr (Sum.inr (a, b, c)) => fun x => ikP4 g Z ω_skew x ![a, b, c]

/-- Index type for the `480` transport components `H = (B, ∂B, Ḃ, ∂Ḃ, P, ∂P)`. -/
abbrev ikTransIdx4 : Type := ikBaseTransIdx4 × Option (Fin 4)

/-- Full transport scalar family `H_j` (`0`-jets and `1`-jets of `(B, Ḃ, P)`). -/
def ikTransField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4)
    (p : ikTransIdx4) : Vec4 → ℝ :=
  match p.2 with
  | none => ikBaseTransField4 g L Z ω_skew p.1
  | some μ => pderiv4 μ (ikBaseTransField4 g L Z ω_skew p.1)

/-- Index type for the full `(G, ∂G, H)` scalar jet family on the RHS of `(2.25)`. -/
abbrev ikFullJetIdx4 : Type := (ikWaveIdx4 × Option (Fin 4)) ⊕ ikTransIdx4

/-- Unified scalar jet family `(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)`. -/
def ikFullJetField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) :
    ikFullJetIdx4 → Vec4 → ℝ
  | Sum.inl (i, none) => ikWaveField4 g Z ω_skew i
  | Sum.inl (i, some μ) => pderiv4 μ (ikWaveField4 g Z ω_skew i)
  | Sum.inr p => ikTransField4 g L Z ω_skew p

private lemma mem_ikFullJet_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikW4 g Z ω_skew x α) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; rw [hα]
  exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inl ((α 0, α 1, α 2, α 3), none))

private lemma mem_ikFullJet_pderiv_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (μ : Fin 4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (pderiv4 μ (fun x => ikW4 g Z ω_skew x α)) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; arg 2; ext x; rw [hα]
  exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inl ((α 0, α 1, α 2, α 3), some μ))

private lemma mem_ikFullJet_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikB4 g Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b), none))

private lemma mem_ikFullJet_pderiv_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (μ a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (pderiv4 μ (fun x => ikB4 g Z ω_skew x ![a, b])) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b), some μ))

private lemma mem_ikFullJet_Bdot {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikBdot4 g L Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inl (a, b)), none))

private lemma mem_ikFullJet_P {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b c : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikP4 g Z ω_skew x ![a, b, c]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inr (a, b, c)), none))

private lemma mem_ikFullJet_trans {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (p : ikTransIdx4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (ikTransField4 g L Z ω_skew p) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inr p)

private lemma mem_ikFullJet_Pi {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDerivMetric4 Z g x a b) :=
  ((mem_ikFullJet_B g L Z ω_skew a b).add (mem_ikFullJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).1

private lemma mem_ikFullJet_omega {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ω_skew x a b) :=
  ((mem_ikFullJet_B g L Z ω_skew a b).sub (mem_ikFullJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).2

private lemma mem_ikFullJet_covDeriv_B {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (u a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => covDeriv04 g 2 (ikB4 g Z ω_skew) x (Fin.cons u ![a, b])) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have h1 := mem_ikFullJet_pderiv_B (U := U) g L Z ω_skew u a b
  have h2 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ τ : Fin 4,
        (christoffel4 g x τ u a * ikB4 g Z ω_skew x ![τ, b] +
         christoffel4 g x τ u b * ikB4 g Z ω_skew x ![a, τ])) :=
    IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
      ((mem_ikFullJet_B g L Z ω_skew τ b).smul_smooth
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet τ u a)).add
      ((mem_ikFullJet_B g L Z ω_skew a τ).smul_smooth
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet τ u b))
  refine (h1.sub h2).congr fun x _ => ?_
  rw [covDeriv04_cons, Fin.sum_univ_two]
  have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
    intro τ; ext i; fin_cases i <;> simp
  have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
    intro τ; ext i; fin_cases i <;> simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hu0, hu1, ← Finset.sum_add_distrib]

private lemma mem_ikFullJet_deformConnUp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (a b ρ : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => deformConnUp4 g Z x a b ρ) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hlow : ∀ μ : Fin 4, IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => deformConnLow4 g Z x a b μ) := by
    intro μ
    have hc : (![b, a, μ] : Fin 3 → Fin 4) = Fin.cons b ![a, μ] := by ext i; fin_cases i <;> rfl
    have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 2 (ikB4 g Z ω_skew) x ![b, a, μ]) := by
      rw [hc]; exact mem_ikFullJet_covDeriv_B hg L Z ω_skew b a μ
    have hP : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => (1 / 2 : ℝ) * ikP4 g Z ω_skew x ![a, μ, b]) :=
      (mem_ikFullJet_P g L Z ω_skew a μ b).smul_smooth contDiffOn_const
    refine (hB.add hP).congr fun x hx => ?_
    have hd := deformConnLow4_sub_covDeriv_ikB4 hg hZ hω hx a b μ
    linarith
  refine (IsSmoothLinCombOn.sum Finset.univ fun μ _ =>
    (hlow μ).smul_smooth
      (contDiffOn_matrix_inv_entry4 hg.open_domain hg.smooth hdet ρ μ)).congr fun x _ => ?_
  rfl

private lemma mem_ikFullJet_lieDerivR {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (riemannTensor04 g) x α) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hR := fun a b c d => contDiffOn_riemannLow4 hg.open_domain hg.smooth hdet a b c d
  have hgi := fun σ τ => contDiffOn_matrix_inv_entry4 hg.open_domain hg.smooth hdet σ τ
  have hbox : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => boxProdR4 g (ikB4 g Z ω_skew) x α) := by
    unfold boxProdR4
    refine IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
      IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
        (((((mem_ikFullJet_B g L Z ω_skew (α 0) σ).mul_smooth (hR τ (α 1) (α 2) (α 3))).add
           ((mem_ikFullJet_B g L Z ω_skew (α 1) σ).mul_smooth (hR (α 0) τ (α 2) (α 3)))).add
          ((mem_ikFullJet_B g L Z ω_skew (α 2) σ).mul_smooth (hR (α 0) (α 1) τ (α 3)))).add
         ((mem_ikFullJet_B g L Z ω_skew (α 3) σ).mul_smooth (hR (α 0) (α 1) (α 2) τ))).smul_smooth
            (hgi σ τ)
  refine ((mem_ikFullJet_W g L Z ω_skew α).add hbox).congr fun x _ => ?_
  dsimp only [ikW4]; ring

/-- Lowering identity `riemann4 g x τ a f c = ∑ s, (g x)⁻¹ τ s * riemannLow4 g x s a f c`. -/
private lemma riemann4_eq_inv_mul_riemannLow4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {x : Vec4} (hx : x ∈ U) (τ a f c : Fin 4) :
    riemann4 g x τ a f c = ∑ s : Fin 4, (g x)⁻¹ τ s * riemannLow4 g x s a f c := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  unfold riemannLow4
  have hinv : ∀ r : Fin 4, (∑ s : Fin 4, (g x)⁻¹ τ s * g x s r) = if τ = r then 1 else 0 := by
    intro r
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) τ) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  symm
  trans (∑ r : Fin 4, (∑ s : Fin 4, (g x)⁻¹ τ s * g x s r) * riemann4 g x r a f c)
  · trans (∑ s : Fin 4, ∑ r : Fin 4, (g x)⁻¹ τ s * (g x s r * riemann4 g x r a f c))
    · exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
  · simp_rw [hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Permutation covariance of `lieDeriv04`: reindexing slots by `e : Equiv.Perm (Fin k)` commutes
with `lieDeriv04`. -/
private lemma lieDeriv04_perm (Z : VecField4) {k : ℕ} (e : Equiv.Perm (Fin k))
    (T : Tensor04 k) (x : Vec4) (γ : Fin k → Fin 4) :
    lieDeriv04 Z k (fun y δ => T y (δ ∘ e)) x γ = lieDeriv04 Z k T x (γ ∘ e) := by
  unfold lieDeriv04
  congr 1
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hupd : (Function.update γ (e i) ρ) ∘ e = Function.update (γ ∘ e) i ρ := by
    ext m
    by_cases hm : m = i
    · subst hm; simp
    · have hne : e m ≠ e i := e.injective.ne hm
      simp [hm, hne]
  dsimp only; rw [Function.comp_apply, hupd]

/-- Leibniz rule of `lieDeriv04` on the 8-index tensor product `R ⊗ R : Tensor04 8`. -/
private lemma lieDeriv04_riemann_tensorProd {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (Z : VecField4)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 8 → Fin 4) :
    lieDeriv04 Z 8
      (fun y δ =>
        riemannLow4 g y (δ 0) (δ 1) (δ 2) (δ 3) *
          riemannLow4 g y (δ 4) (δ 5) (δ 6) (δ 7)) x γ =
      lieDeriv04 Z 4 (riemannTensor04 g) x ![γ 0, γ 1, γ 2, γ 3] *
        riemannLow4 g x (γ 4) (γ 5) (γ 6) (γ 7) +
      riemannLow4 g x (γ 0) (γ 1) (γ 2) (γ 3) *
        lieDeriv04 Z 4 (riemannTensor04 g) x ![γ 4, γ 5, γ 6, γ 7] := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_d : ∀ a b c d : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y a b c d) x :=
    fun a b c d => (((contDiffOn_riemannLow4 hU hg.smooth hdet a b c d).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  unfold lieDeriv04 riemannTensor04
  have hp : ∀ σ : Fin 4,
      pderiv4 σ (fun y =>
        riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3) *
          riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x =
      pderiv4 σ (fun y => riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3)) x *
        riemannLow4 g x (γ 4) (γ 5) (γ 6) (γ 7) +
      riemannLow4 g x (γ 0) (γ 1) (γ 2) (γ 3) *
        pderiv4 σ (fun y => riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x :=
    fun σ => pderiv4_mul (hR_d _ _ _ _) (hR_d _ _ _ _) σ
  simp_rw [hp]
  conv_lhs => arg 2; rw [Fin.sum_univ_eight]
  conv_rhs => arg 1; arg 1; arg 2; rw [Fin.sum_univ_four]
  conv_rhs => arg 2; arg 2; arg 2; rw [Fin.sum_univ_four]
  have h40 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 0 ρ = ![ρ, q, r, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h41 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 1 ρ = ![p, ρ, r, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h42 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 2 ρ = ![p, q, ρ, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h43 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 3 ρ = ![p, q, r, ρ] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  simp_rw [h40, h41, h42, h43]
  have h8 : ∀ (j i : Fin 8) (ρ : Fin 4),
      Function.update γ j ρ i = if i = j then ρ else γ i := fun j i ρ => Function.update_apply γ j ρ i
  simp_rw [h8]
  dsimp
  simp only [Fin.sum_univ_four]; ring

/-- For any permutation `e : Equiv.Perm (Fin 8)` of the 8 slots `(τ, s, f, e', a, b, c, d)`,
the Lie derivative `ℒ_Z` of `trace014 g 4 (trace014 g 6 ((R ⊗ R) ∘ e))` lies in `ℳ(fullJet)`. -/
private lemma mem_ikFullJet_lieDeriv_double_trace_perm
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (e : Equiv.Perm (Fin 8)) (α : Fin 4 → Fin 4) :
    let RR_e : Tensor04 8 := fun y δ =>
      riemannLow4 g y ((δ ∘ e) 0) ((δ ∘ e) 1) ((δ ∘ e) 2) ((δ ∘ e) 3) *
        riemannLow4 g y ((δ ∘ e) 4) ((δ ∘ e) 5) ((δ ∘ e) 6) ((δ ∘ e) 7)
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (trace014 g 4 (trace014 g 6 RR_e)) x α) := by
  intro RR_e
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
  have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU hg.smooth hdet p q
  have hZ1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hRRe_cd : ∀ δ : Fin 8 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => RR_e y δ) U :=
    fun δ => (hR_cd _ _ _ _).mul (hR_cd _ _ _ _)
  have htr6_cd : ∀ β : Fin 6 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => trace014 g 6 RR_e y β) U :=
    fun β => ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      (hgi_cd p q).mul (hRRe_cd _)
  have hLRRe_mem : ∀ δ : Fin 8 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 8 RR_e x δ) := by
    intro δ
    have h1 := (mem_ikFullJet_lieDerivR hg L Z ω_skew
      ![(δ ∘ e) 0, (δ ∘ e) 1, (δ ∘ e) 2, (δ ∘ e) 3]).smul_smooth
      (hR_cd ((δ ∘ e) 4) ((δ ∘ e) 5) ((δ ∘ e) 6) ((δ ∘ e) 7))
    have h2 := (mem_ikFullJet_lieDerivR hg L Z ω_skew
      ![(δ ∘ e) 4, (δ ∘ e) 5, (δ ∘ e) 6, (δ ∘ e) 7]).smul_smooth
      (hR_cd ((δ ∘ e) 0) ((δ ∘ e) 1) ((δ ∘ e) 2) ((δ ∘ e) 3))
    refine (h1.add h2).congr fun x hx => ?_
    have hp := lieDeriv04_perm Z e
      (fun y γ => riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3) *
        riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x δ
    change lieDeriv04 Z 8 RR_e x δ = _ at hp
    rw [hp, lieDeriv04_riemann_tensorProd hg Z hx (δ ∘ e)]; ring
  have hLtr6_mem : ∀ β : Fin 6 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 6 (trace014 g 6 RR_e) x β) := by
    intro β
    have hA : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * lieDeriv04 Z 8 RR_e x (Fin.cons p (Fin.cons q β))) :=
      IsSmoothLinCombOn.sum Finset.univ fun p _ =>
        IsSmoothLinCombOn.sum Finset.univ fun q _ =>
          (hLRRe_mem (Fin.cons p (Fin.cons q β))).smul_smooth (hgi_cd p q)
    have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ p q * (g x)⁻¹ ρ σ * RR_e x (Fin.cons ρ (Fin.cons q β))) *
            lieDerivMetric4 Z g x p σ) :=
      IsSmoothLinCombOn.sum Finset.univ fun p _ =>
        IsSmoothLinCombOn.sum Finset.univ fun q _ =>
          IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
            IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
              (mem_ikFullJet_Pi hg L Z hω_skew p σ).smul_smooth
                (((hgi_cd p q).mul (hgi_cd ρ σ)).mul (hRRe_cd _))
    refine (hA.sub hB).congr fun x hx => ?_
    rw [lieDeriv04_trace014 hg hZ1 (fun δ => (hRRe_cd δ).of_le (by simp)) hx β]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hA4 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ f : Fin 4, ∑ e' : Fin 4,
        (g x)⁻¹ f e' * lieDeriv04 Z 6 (trace014 g 6 RR_e) x (Fin.cons f (Fin.cons e' α))) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e' _ =>
        (hLtr6_mem (Fin.cons f (Fin.cons e' α))).smul_smooth (hgi_cd f e')
  have hB4 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ f : Fin 4, ∑ e' : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ((g x)⁻¹ f e' * (g x)⁻¹ ρ σ * trace014 g 6 RR_e x (Fin.cons ρ (Fin.cons e' α))) *
          lieDerivMetric4 Z g x f σ) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e' _ =>
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
            (mem_ikFullJet_Pi hg L Z hω_skew f σ).smul_smooth
              (((hgi_cd f e').mul (hgi_cd ρ σ)).mul (htr6_cd _))
  refine (hA4.sub hB4).congr fun x hx => ?_
  rw [lieDeriv04_trace014 hg hZ1 (fun β => (htr6_cd β).of_le (by simp)) hx α]
  congr 1
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

private def mkPerm8 (f g : Fin 8 → Fin 8)
    (hfg : ∀ i : Fin 8, g (f i) = i) (hgf : ∀ i : Fin 8, f (g i) = i) : Equiv.Perm (Fin 8) :=
  ⟨f, g, hfg, hgf⟩

private def ikPerm8_1 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 4, 2, 6, 0, 5, 7, 3] ![4, 0, 2, 7, 1, 5, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_2 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 5, 2, 6, 4, 0, 7, 3] ![5, 0, 2, 7, 4, 1, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_3 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 7, 2, 6, 4, 5, 0, 3] ![6, 0, 2, 7, 4, 5, 3, 1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_4 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 3, 2, 6, 4, 5, 7, 0] ![7, 0, 2, 1, 4, 5, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_5 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 4, 2, 7, 0, 5, 3, 6] ![4, 0, 2, 6, 1, 5, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_6 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 5, 2, 7, 4, 0, 3, 6] ![5, 0, 2, 6, 4, 1, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_7 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 3, 2, 7, 4, 5, 0, 6] ![6, 0, 2, 1, 4, 5, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
private def ikPerm8_8 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 6, 2, 7, 4, 5, 3, 0] ![7, 0, 2, 6, 4, 5, 1, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

/-- **Ionescu–Klainerman Lemma 2.8** (`J. Amer. Math. Soc.` 26 (2013), §2.1): on any pure-vacuum
open domain `U`, the scalar wave operator `waveOp4 g (fun y => ikW4 g Z ω_skew y α)` of every
component of `W = ℒ_Z R - B ⊙ R` belongs to `IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)`
(i.e. `ℳ(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)`). -/
private lemma ik_lemma_2_8_wave_W
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (waveOp4 g (fun y => ikW4 g Z ω_skew y α)) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y γ) U :=
    fun γ => contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)
  have hDR_cd := contDiffOn_covDeriv04 hU hg.smooth hdet hR_cd
  have hDDR_cd := contDiffOn_covDeriv04 hU hg.smooth hdet hDR_cd
  have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU hg.smooth hdet p q
  have hΓ_cd := fun τ u v => contDiffOn_christoffel4 hU hg.smooth hdet τ u v
  have hZ1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hZ2 : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z ω_skew y γ) U :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω (γ 0) (γ 1)))
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z ω_skew y γ) U := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU hg.smooth hdet (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU hg.smooth hdet (k := 2) (fun δ => hω (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g Z ω_skew y γ) U := by
    intro γ; unfold ikW4 boxProdR4
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y γ) U := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU (hZ ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    exact ((((hB_cd _).mul (hRl _ _ _ _)).add ((hB_cd _).mul (hRl _ _ _ _))).add
           ((hB_cd _).mul (hRl _ _ _ _))).add ((hB_cd _).mul (hRl _ _ _ _))
  -- Step 1: `waveOp4 g (W · α) - trace014 g 4 (D² W) · α ∈ ℳ(fullJet)`
  have hDW_mem : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 4 (ikW4 g Z ω_skew) x β) := by
    intro β
    let tailβ : Fin 4 → Fin 4 := fun j => β j.succ
    have h1 := mem_ikFullJet_pderiv_W (U := U) g L Z ω_skew (β 0) tailβ
    have h2 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x τ (β 0) (tailβ j) *
            ikW4 g Z ω_skew x (Function.update tailβ j τ)) :=
      IsSmoothLinCombOn.sum Finset.univ fun j _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (mem_ikFullJet_W g L Z ω_skew (Function.update tailβ j τ)).smul_smooth
            (hΓ_cd τ (β 0) (tailβ j))
    refine (h1.sub h2).congr fun x _ => ?_
    have hc : β = Fin.cons (β 0) tailβ := by ext m; refine Fin.cases ?_ ?_ m <;> simp [tailβ]
    conv_lhs => rw [hc, covDeriv04_cons]
  have hwave_diff : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => waveOp4 g (fun y => ikW4 g Z ω_skew y α) x -
        trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew))) x α) := by
    have hfe : ∀ f e : Fin 4, IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => (pderiv4 f (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x -
            ∑ σ : Fin 4, christoffel4 g x σ f e * pderiv4 σ (fun y => ikW4 g Z ω_skew y α) x) -
          covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew)) x
            (Fin.cons f (Fin.cons e α))) := by
      intro f e
      have hA : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
            (pderiv4 f (fun y => christoffel4 g y τ e (α j)) x *
              ikW4 g Z ω_skew x (Function.update α j τ) +
             christoffel4 g x τ e (α j) *
              pderiv4 f (fun y => ikW4 g Z ω_skew y (Function.update α j τ)) x)) :=
        IsSmoothLinCombOn.sum Finset.univ fun j _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            ((mem_ikFullJet_W g L Z ω_skew (Function.update α j τ)).smul_smooth
              (contDiffOn_pderiv4_top f hU (hΓ_cd τ e (α j)))).add
            ((mem_ikFullJet_pderiv_W g L Z ω_skew f (Function.update α j τ)).smul_smooth
              (hΓ_cd τ e (α j)))
      have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ σ : Fin 4, ∑ j : Fin 4, ∑ τ : Fin 4,
            (christoffel4 g x σ f e * christoffel4 g x τ σ (α j)) *
              ikW4 g Z ω_skew x (Function.update α j τ)) :=
        IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
          IsSmoothLinCombOn.sum Finset.univ fun j _ =>
            IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
              (mem_ikFullJet_W g L Z ω_skew (Function.update α j τ)).smul_smooth
                ((hΓ_cd σ f e).mul (hΓ_cd τ σ (α j)))
      have hC : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ f (α j) *
              covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons e (Function.update α j τ))) :=
        IsSmoothLinCombOn.sum Finset.univ fun j _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (hDW_mem (Fin.cons e (Function.update α j τ))).smul_smooth (hΓ_cd τ f (α j))
      refine ((hA.sub hB).add hC).congr fun x hx => ?_
      rw [covDeriv04_cons, Fin.sum_univ_succ (n := 4)]
      have hu0 : ∀ σ : Fin 4,
          Function.update (Fin.cons e α : Fin 5 → Fin 4) 0 σ = (Fin.cons σ α : Fin 5 → Fin 4) := by
        intro σ; ext r; refine Fin.cases ?_ ?_ r <;> simp
      have hus : ∀ (j : Fin 4) (τ : Fin 4),
          Function.update (Fin.cons e α : Fin 5 → Fin 4) j.succ τ =
            (Fin.cons e (Function.update α j τ) : Fin 5 → Fin 4) := by
        intro j τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            simp [hij, hs]
      try simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hu0, hus]
      have hd_DW :
          pderiv4 f (fun y => covDeriv04 g 4 (ikW4 g Z ω_skew) y (Fin.cons e α)) x =
            pderiv4 f (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x -
              ∑ j : Fin 4, ∑ τ : Fin 4,
                (pderiv4 f (fun y => christoffel4 g y τ e (α j)) x *
                  ikW4 g Z ω_skew x (Function.update α j τ) +
                 christoffel4 g x τ e (α j) *
                  pderiv4 f (fun y => ikW4 g Z ω_skew y (Function.update α j τ)) x) := by
        simp_rw [covDeriv04_cons]
        have hd1 : DifferentiableAt ℝ (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x :=
          (((contDiffOn_pderiv4_top e hU (hW_cd α)).contDiffAt
            (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd_Γ : ∀ j τ : Fin 4, DifferentiableAt ℝ (fun y => christoffel4 g y τ e (α j)) x :=
          fun j τ => (((hΓ_cd τ e (α j)).contDiffAt (hU.mem_nhds hx)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_W' : ∀ γ : Fin 4 → Fin 4, DifferentiableAt ℝ (fun y => ikW4 g Z ω_skew y γ) x :=
          fun γ => (((hW_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        rw [pderiv4_sub hd1 (DifferentiableAt.fun_sum fun j _ =>
          DifferentiableAt.fun_sum fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        congr 1
        rw [pderiv4_sum Finset.univ (fun j _ =>
          DifferentiableAt.fun_sum fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv4_sum Finset.univ (fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hd_Γ j τ) (hd_W' _) f
      rw [hd_DW]
      have hσ : ∀ σ : Fin 4,
          covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons σ α) =
            pderiv4 σ (fun y => ikW4 g Z ω_skew y α) x -
              ∑ j : Fin 4, ∑ τ : Fin 4,
                christoffel4 g x τ σ (α j) * ikW4 g Z ω_skew x (Function.update α j τ) :=
        fun σ => covDeriv04_cons g 4 (ikW4 g Z ω_skew) x σ α
      simp_rw [hσ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring
    refine (IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e _ =>
        (hfe f e).smul_smooth (hgi_cd f e)).congr fun x _ => ?_
    unfold waveOp4 trace014
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  -- Step 2: First-order decomposition `D_e W = ℒ_Z (D_e R) + S_rem` with `S_rem ∈ ℳ(B, P)`
  let S_rem : Tensor04 5 := fun x β =>
    let e := β 0
    let γ : Fin 4 → Fin 4 := fun j => β j.succ
    ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
      ((1 / 2 : ℝ) * ikP4 g Z ω_skew x ![γ j, μ, e] *
          riemannTensor04 g x (Function.update γ j ρ) -
       ikB4 g Z ω_skew x ![γ j, μ] *
          covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))
  have hDW_split : ∀ x ∈ U, ∀ β : Fin 5 → Fin 4,
      covDeriv04 g 4 (ikW4 g Z ω_skew) x β =
        lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) x β + S_rem x β := by
    intro x hx β
    let e := β 0
    let γ : Fin 4 → Fin 4 := fun j => β j.succ
    have hβ : β = Fin.cons e γ := by ext m; refine Fin.cases ?_ ?_ m <;> simp [e, γ]
    have hLR_cd : ∀ δ : Fin 4 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y δ) U := by
      intro δ; unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hR_cd δ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (δ j) hU (hZ ρ)).mul (hR_cd _))
    have hRlow_cd := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    have hbox_cd : ∀ δ : Fin 4 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => boxProdR4 g (ikB4 g Z ω_skew) y δ) U := by
      intro δ; unfold boxProdR4
      refine ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_
      exact ((((hB_cd _).mul (hRlow_cd _ _ _ _)).add ((hB_cd _).mul (hRlow_cd _ _ _ _))).add
             ((hB_cd _).mul (hRlow_cd _ _ _ _))).add ((hB_cd _).mul (hRlow_cd _ _ _ _))
    have hD_sub : covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons e γ) =
        covDeriv04 g 4 (lieDeriv04 Z 4 (riemannTensor04 g)) x (Fin.cons e γ) -
        covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) := by
      rw [covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
      have hd1 : DifferentiableAt ℝ (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y γ) x :=
        (((hLR_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => boxProdR4 g (ikB4 g Z ω_skew) y γ) x :=
        (((hbox_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      unfold ikW4
      rw [pderiv4_sub hd1 hd2 e]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hD_LR : covDeriv04 g 4 (lieDeriv04 Z 4 (riemannTensor04 g)) x (Fin.cons e γ) =
        lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons e γ) +
        ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
            riemannTensor04 g x (Function.update γ j ρ) := by
      have hc := covDeriv04_lieDeriv04_comm hg hZ2 (fun δ => (hR_cd δ).of_le (by simp)) hx e γ
      have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
        have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
        simpa [Matrix.transpose_apply] using this
      have hup_sum :
          (∑ j : Fin 4, ∑ ρ : Fin 4,
            deformConnUp4 g Z x (γ j) e ρ * riemannTensor04 g x (Function.update γ j ρ)) =
          (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
            (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
              riemannTensor04 g x (Function.update γ j ρ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold deformConnUp4
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [his ρ μ]
      rw [hup_sum] at hc; linarith
    let T_slot : Fin 4 → Tensor04 6 := fun j z δ =>
      let γ' : Fin 4 → Fin 4 := fun i => δ i.succ.succ
      ikB4 g Z ω_skew z ![γ' j, δ 0] * riemannTensor04 g z (Function.update γ' j (δ 1))
    have hbox_eq_slots : ∀ z : Vec4, ∀ δ : Fin 4 → Fin 4,
        boxProdR4 g (ikB4 g Z ω_skew) z δ =
          ∑ j : Fin 4, trace014 g 4 (T_slot j) z δ := by
      intro z δ
      unfold boxProdR4 trace014
      conv_rhs => rw [Fin.sum_univ_four]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hfac4 : ∀ a b0 b1 b2 b3 : ℝ,
          a * b0 + a * b1 + a * b2 + a * b3 = a * (b0 + b1 + b2 + b3) := by intros; ring
      rw [hfac4]; rfl
    have hT_slot_cd : ∀ (j : Fin 4) (δ : Fin 6 → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T_slot j z δ) U :=
      fun j δ => (hB_cd _).mul (hR_cd _)
    have hD_Tslot : ∀ (j : Fin 4) (μ ρ : Fin 4),
        covDeriv04 g 6 (T_slot j) x (Fin.cons e (Fin.cons μ (Fin.cons ρ γ))) =
          covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
          ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)) := by
      intro j μ ρ
      have hc2 : (![e, γ j, μ] : Fin 3 → Fin 4) = Fin.cons e ![γ j, μ] := by
        ext i; fin_cases i <;> rfl
      rw [covDeriv04_cons, hc2, covDeriv04_cons, covDeriv04_cons]
      have hdB : DifferentiableAt ℝ (fun y => ikB4 g Z ω_skew y ![γ j, μ]) x :=
        (((hB_cd ![γ j, μ]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hdR : DifferentiableAt ℝ (fun y => riemannTensor04 g y (Function.update γ j ρ)) x :=
        (((hR_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hfn : (fun y => T_slot j y (Fin.cons μ (Fin.cons ρ γ))) =
          (fun y => ikB4 g Z ω_skew y ![γ j, μ] *
            riemannTensor04 g y (Function.update γ j ρ)) := by
        ext y; dsimp [T_slot]; simp only [Fin.cons_zero, Fin.cons_succ]; rfl
      rw [hfn, pderiv4_mul hdB hdR e, Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4), Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4,
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) 0 τ =
            (Fin.cons τ (Fin.cons ρ γ) : Fin 6 → Fin 4) := by
        intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
      have hu1 : ∀ τ : Fin 4,
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) (0 : Fin 5).succ τ =
            (Fin.cons μ (Fin.cons τ γ) : Fin 6 → Fin 4) := by
        intro τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
        · intro s; refine Fin.cases ?_ ?_ s
          · simp
          · intro i
            have hne : i.succ.succ ≠ (0 : Fin 5).succ :=
              Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
            rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      have hus : ∀ (i : Fin 4) (τ : Fin 4),
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) i.succ.succ τ =
            (Fin.cons μ (Fin.cons ρ (Function.update γ i τ)) : Fin 6 → Fin 4) := by
        intro i τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
        · intro s; refine Fin.cases ?_ ?_ s
          · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero i).symm),
                Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
          · intro m; by_cases hm : m = i
            · subst hm; simp
            · have hs1 : m.succ ≠ i.succ := Fin.succ_inj.not.mpr hm
              have hs2 : m.succ.succ ≠ i.succ.succ := Fin.succ_inj.not.mpr hs1
              simp [hm, hs2]
      try simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hu0, hu1, hus]
      have h20 : ∀ τ : Fin 4, Function.update (![γ j, μ] : Fin 2 → Fin 4) 0 τ = ![τ, μ] := by
        intro τ; ext i; fin_cases i <;> simp
      have h21 : ∀ τ : Fin 4, Function.update (![γ j, μ] : Fin 2 → Fin 4) 1 τ = ![γ j, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [h20, h21]
      dsimp only [T_slot]
      have hc6 : ∀ (a b : Fin 4) (f : Fin 4 → Fin 4),
          (Fin.cons a (Fin.cons b f) : Fin 6 → Fin 4) 1 = b := fun _ _ _ => rfl
      have heta4 : ∀ (f : Fin 4 → Fin 4), (fun i : Fin 4 => f i) = f := fun _ => rfl
      simp only [Fin.cons_zero, Fin.cons_succ, hc6, heta4]
      have hij_split :
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (γ i) *
              (ikB4 g Z ω_skew x ![Function.update γ i τ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ i τ) j ρ))) =
          (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
            (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) +
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (Function.update γ j ρ i) *
              (ikB4 g Z ω_skew x ![γ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) -
          (∑ τ : Fin 4, christoffel4 g x τ e ρ *
            (ikB4 g Z ω_skew x ![γ j, μ] * riemannTensor04 g x (Function.update γ j τ))) := by
        have hi_term : ∀ i : Fin 4,
            (∑ τ : Fin 4,
              christoffel4 g x τ e (γ i) *
                (ikB4 g Z ω_skew x ![Function.update γ i τ j, μ] *
                 riemannTensor04 g x (Function.update (Function.update γ i τ) j ρ))) -
            (∑ τ : Fin 4,
              christoffel4 g x τ e (Function.update γ j ρ i) *
                (ikB4 g Z ω_skew x ![γ j, μ] *
                 riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) =
            if i = j then
              (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
                (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) -
              (∑ τ : Fin 4, christoffel4 g x τ e ρ *
                (ikB4 g Z ω_skew x ![γ j, μ] * riemannTensor04 g x (Function.update γ j τ)))
            else 0 := by
          intro i
          by_cases h : i = j
          · subst h
            simp only [↓reduceIte, Function.update_self, Function.update_idem]
          · simp only [h, ↓reduceIte]
            have h1 : ∀ τ : Fin 4, Function.update γ i τ j = γ j :=
              fun τ => Function.update_of_ne (Ne.symm h) _ _
            have h2 : Function.update γ j ρ i = γ i :=
              Function.update_of_ne h _ _
            have h3 : ∀ τ : Fin 4,
                Function.update (Function.update γ i τ) j ρ =
                  Function.update (Function.update γ j ρ) i τ :=
              fun τ => Function.update_comm h _ _ _
            simp_rw [h1, h2, h3]; ring
        have hsum_diff := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi_term i)
        rw [Finset.sum_sub_distrib] at hsum_diff
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_diff
        linarith
      rw [hij_split, sub_mul, add_mul, mul_sub]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hcomm :
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (Function.update γ j ρ i) *
              (ikB4 g Z ω_skew x ![γ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) =
          (∑ i : Fin 4, ∑ τ : Fin 4,
            ikB4 g Z ω_skew x ![γ j, μ] *
              (christoffel4 g x τ e (Function.update γ j ρ i) *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => by ring
      have hcomm0 :
          (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
            (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) =
          (∑ τ : Fin 4, (christoffel4 g x τ e (γ j) * ikB4 g Z ω_skew x ![τ, μ]) *
            riemannTensor04 g x (Function.update γ j ρ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      have hcomm1 :
          (∑ τ : Fin 4, christoffel4 g x τ e μ *
            (ikB4 g Z ω_skew x ![γ j, τ] * riemannTensor04 g x (Function.update γ j ρ))) =
          (∑ τ : Fin 4, (christoffel4 g x τ e μ * ikB4 g Z ω_skew x ![γ j, τ]) *
            riemannTensor04 g x (Function.update γ j ρ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      rw [hcomm, hcomm0, hcomm1]
      ring
    have hD_box : covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) =
        ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) := by
      have htr_cd : ∀ j : Fin 4, ∀ δ : Fin 4 → Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => trace014 g 4 (T_slot j) z δ) U :=
        fun j δ => ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
          (hgi_cd p q).mul (hT_slot_cd j _)
      have hlin_sum :
          covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) =
            ∑ j : Fin 4, covDeriv04 g 4 (trace014 g 4 (T_slot j)) x (Fin.cons e γ) := by
        rw [covDeriv04_cons]
        simp_rw [hbox_eq_slots, covDeriv04_cons]
        have hd_j : ∀ j : Fin 4, DifferentiableAt ℝ (fun z => trace014 g 4 (T_slot j) z γ) x :=
          fun j => (((htr_cd j γ).contDiffAt (hU.mem_nhds hx)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_sum Finset.univ (fun j _ => hd_j j) e]
        simp_rw [Finset.mul_sum]
        simp only [Fin.sum_univ_four]; ring
      rw [hlin_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [covDeriv04_trace014 hg (fun δ => (hT_slot_cd j δ).of_le (by simp)) hx e γ]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by
        rw [hD_Tslot j μ ρ]
    rw [hβ, hD_sub, hD_LR, hD_box]
    dsimp only [S_rem]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hdiff_j :
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
            riemannTensor04 g x (Function.update γ j ρ)) -
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) =
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          ((1 / 2 : ℝ) * ikP4 g Z ω_skew x ![γ j, μ, e] *
            riemannTensor04 g x (Function.update γ j ρ) -
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hd := deformConnLow4_sub_covDeriv_ikB4 hg hZ hω hx (γ j) e μ
      have hlin :
          deformConnLow4 g Z x (γ j) e μ * riemannTensor04 g x (Function.update γ j ρ) -
            (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
              riemannTensor04 g x (Function.update γ j ρ) +
             ikB4 g Z ω_skew x ![γ j, μ] *
              covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) =
          (deformConnLow4 g Z x (γ j) e μ -
              covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ]) *
            riemannTensor04 g x (Function.update γ j ρ) -
          ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)) := by
        ring
      have hpull_g :
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
              riemannTensor04 g x (Function.update γ j ρ) -
            (g x)⁻¹ μ ρ *
              (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
                riemannTensor04 g x (Function.update γ j ρ) +
               ikB4 g Z ω_skew x ![γ j, μ] *
                covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) =
          (g x)⁻¹ μ ρ *
            (deformConnLow4 g Z x (γ j) e μ * riemannTensor04 g x (Function.update γ j ρ) -
              (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
                riemannTensor04 g x (Function.update γ j ρ) +
               ikB4 g Z ω_skew x ![γ j, μ] *
                covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) := by
        ring
      rw [hpull_g, hlin, hd]
    linarith
  -- Step 3: `S_rem` lies in the `(B, P)` sub-basis, so `covDeriv04 g 5 S_rem ∈ ℳ(fullJet)`
  let bpBasis : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4) → Vec4 → ℝ
    | Sum.inl (a, b) => fun x => ikB4 g Z ω_skew x ![a, b]
    | Sum.inr (a, b, c) => fun x => ikP4 g Z ω_skew x ![a, b, c]
  have hbp_diff : ∀ m : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4),
      DifferentiableOn ℝ (bpBasis m) U := by
    intro m; rcases m with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact (hB_cd ![a, b]).differentiableOn (by simp)
    · exact (hP_cd ![a, b, c]).differentiableOn (by simp)
  have hbp_jet_in_full :
      ∀ p : ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)) × Option (Fin 4),
        IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (match p.2 with
           | none => bpBasis p.1
           | some μ => pderiv4 μ (bpBasis p.1)) := by
    intro p; rcases p with ⟨⟨a, b⟩ | ⟨a, b, c⟩, none | μ⟩
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inl (a, b), none)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inl (a, b), some μ)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inr (Sum.inr (a, b, c)), none)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inr (Sum.inr (a, b, c)), some μ)
  have hS_rem_bp : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U bpBasis (fun x => S_rem x β) := by
    intro β
    refine (IsSmoothLinCombOn.sum Finset.univ fun j _ =>
      IsSmoothLinCombOn.sum Finset.univ fun μ _ =>
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          ((((IsSmoothLinCombOn.basis bpBasis (Sum.inr (β j.succ, μ, β 0))).smul_smooth
              contDiffOn_const).mul_smooth (hR_cd (Function.update (fun i => β i.succ) j ρ))).sub
           ((IsSmoothLinCombOn.basis bpBasis (Sum.inl (β j.succ, μ))).mul_smooth
              (hDR_cd (Fin.cons (β 0) (Function.update (fun i => β i.succ) j ρ))))).smul_smooth
                (hgi_cd μ ρ)).congr fun x _ => rfl
  have hS_rem_full : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) (fun x => S_rem x β) :=
    fun β => (hS_rem_bp β).map_basis fun m => hbp_jet_in_full (m, none)
  have hDS_rem_full : ∀ f e : Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 5 S_rem x (Fin.cons f (Fin.cons e α))) := by
    intro f e
    have hp_mem : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (pderiv4 f (fun y => S_rem y (Fin.cons e α))) :=
      ((hS_rem_bp (Fin.cons e α)).pderiv4_jet hU hbp_diff f).map_basis hbp_jet_in_full
    have hc_mem : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ j : Fin 5, ∑ τ : Fin 4,
          christoffel4 g x τ f ((Fin.cons e α : Fin 5 → Fin 4) j) *
            S_rem x (Function.update (Fin.cons e α : Fin 5 → Fin 4) j τ)) :=
      IsSmoothLinCombOn.sum Finset.univ fun j _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (hS_rem_full _).smul_smooth (hΓ_cd _ _ _)
    exact (hp_mem.sub hc_mem).congr fun x _ => covDeriv04_cons g 5 S_rem x f (Fin.cons e α)
  -- Step 4: `trace014 g 4 (D (ℒ_Z (D R))) · α ∈ ℳ(fullJet)`
  have hD_LDR_mem : ∀ f e : Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
          (Fin.cons f (Fin.cons e α)) -
          lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
            (Fin.cons f (Fin.cons e α))) := by
    intro f e
    refine (IsSmoothLinCombOn.sum Finset.univ fun j _ =>
      IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
        (mem_ikFullJet_deformConnUp4 hg L Z hZ hω ((Fin.cons e α : Fin 5 → Fin 4) j) f ρ).mul_smooth
          (hDR_cd (Function.update (Fin.cons e α : Fin 5 → Fin 4) j ρ))).congr fun x hx => ?_
    exact covDeriv04_lieDeriv04_comm hg hZ2 (fun δ => (hDR_cd δ).of_le (by simp))
      hx f (Fin.cons e α)
  have hL_boxR_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 4
          (trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α) := by
    let es : Fin 8 → Equiv.Perm (Fin 8) :=
      ![ikPerm8_1, ikPerm8_2, ikPerm8_3, ikPerm8_4, ikPerm8_5, ikPerm8_6, ikPerm8_7, ikPerm8_8]
    let Q_term : Fin 8 → Tensor04 4 := fun m =>
      trace014 g 4 (trace014 g 6 (fun z γ =>
        riemannLow4 g z ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
          riemannLow4 g z ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
    have hRlow_cd2 := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    have hQ_cd : ∀ (m : Fin 8) (δ : Fin 4 → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Q_term m z δ) U := by
      intro m δ; dsimp only [Q_term, trace014]
      exact ContDiffOn.sum fun f _ => ContDiffOn.sum fun e _ =>
        (hgi_cd f e).mul (ContDiffOn.sum fun τ _ => ContDiffOn.sum fun s _ =>
          (hgi_cd τ s).mul ((hRlow_cd2 _ _ _ _).mul (hRlow_cd2 _ _ _ _)))
    have hQ_eq : ∀ y ∈ U, ∀ δ : Fin 4 → Fin 4,
        trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y δ =
          ∑ m : Fin 8, Q_term m y δ := by
      intro y hy δ
      have hw := vacuum_wave_riemannLow4 hg_vac hy (δ 0) (δ 1) (δ 2) (δ 3)
      have hcons6 : ∀ f e : Fin 4,
          Fin.cons f (Fin.cons e δ) = ![f, e, δ 0, δ 1, δ 2, δ 3] := by
        intro f e; ext i; fin_cases i <;> rfl
      have hlhs : trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y δ =
          ∑ f : Fin 4, ∑ e : Fin 4,
            (g y)⁻¹ f e *
              covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) y ![f, e, δ 0, δ 1, δ 2, δ 3] :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by
          rw [hcons6 f e]
      rw [hlhs, hw]
      dsimp only [Q_term, trace014]
      trans (∑ f : Fin 4, ∑ e : Fin 4, ∑ m : Fin 8, (g y)⁻¹ f e *
        ∑ τ : Fin 4, ∑ s : Fin 4, (g y)⁻¹ τ s *
          (let γ : Fin 8 → Fin 4 := Fin.cons τ (Fin.cons s (Fin.cons f (Fin.cons e δ)))
           riemannLow4 g y ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
             riemannLow4 g y ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
      · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Fin.sum_univ_eight]
        have hr4 : ∀ τ u v : Fin 4,
            riemann4 g y τ u f v = ∑ s : Fin 4, (g y)⁻¹ τ s * riemannLow4 g y s u f v :=
          fun τ u v => riemann4_eq_inv_mul_riemannLow4 hg hy τ u f v
        simp_rw [hr4]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hfac8_l : ∀ a a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : ℝ,
            a * a0 * b0 + a * a1 * b1 + a * a2 * b2 + a * a3 * b3 +
            a * a4 * b4 + a * a5 * b5 + a * a6 * b6 + a * a7 * b7 =
              a * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 +
                   a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7) := by intros; ring
        have hfac8_r : ∀ a c0 c1 c2 c3 c4 c5 c6 c7 : ℝ,
            a * c0 + a * c1 + a * c2 + a * c3 + a * c4 + a * c5 + a * c6 + a * c7 =
              a * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by intros; ring
        rw [hfac8_l, hfac8_r]
        exact congr_arg ((g y)⁻¹ τ s * ·) rfl
      · trans (∑ f : Fin 4, ∑ m : Fin 8, ∑ e : Fin 4, (g y)⁻¹ f e *
          ∑ τ : Fin 4, ∑ s : Fin 4, (g y)⁻¹ τ s *
            (let γ : Fin 8 → Fin 4 := Fin.cons τ (Fin.cons s (Fin.cons f (Fin.cons e δ)))
             riemannLow4 g y ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
               riemannLow4 g y ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
        · exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
        · rw [Finset.sum_comm]
    refine (IsSmoothLinCombOn.sum Finset.univ fun m _ =>
      mem_ikFullJet_lieDeriv_double_trace_perm hg L Z hZ hω_skew (es m) α).congr fun x hx => ?_
    unfold lieDeriv04
    have hev : (fun y => trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y α) =ᶠ[nhds x]
        (fun y => ∑ m : Fin 8, Q_term m y α) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hQ_eq y hy α
    have hd_m : ∀ m : Fin 8, DifferentiableAt ℝ (fun y => Q_term m y α) x :=
      fun m => (((hQ_cd m α).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hp_sum : ∀ σ : Fin 4,
        pderiv4 σ (fun y => trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y α) x =
          ∑ m : Fin 8, pderiv4 σ (fun y => Q_term m y α) x := by
      intro σ
      rw [pderiv4_eq_of_eventuallyEq hev σ,
          pderiv4_sum Finset.univ (fun m _ => hd_m m) σ]
    simp_rw [hp_sum, hQ_eq x hx, Finset.mul_sum]
    dsimp only [Q_term]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · trans (∑ j : Fin 4, ∑ m : Fin 8, ∑ ρ : Fin 4,
        pderiv4 (α j) (fun y => Z y ρ) x * Q_term m x (Function.update α j ρ))
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
  have htr_LDR_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => trace014 g 4
          (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α) := by
    have hcomm_sum : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)) -
             lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)))) :=
      IsSmoothLinCombOn.sum Finset.univ fun f _ =>
        IsSmoothLinCombOn.sum Finset.univ fun e _ =>
          (hD_LDR_mem f e).smul_smooth (hgi_cd f e)
    have htr_pi : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ f e * (g x)⁻¹ ρ σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) *
            lieDerivMetric4 Z g x f σ) :=
      IsSmoothLinCombOn.sum Finset.univ fun f _ =>
        IsSmoothLinCombOn.sum Finset.univ fun e _ =>
          IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
            IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
              (mem_ikFullJet_Pi hg L Z hω_skew f σ).smul_smooth
                (((hgi_cd f e).mul (hgi_cd ρ σ)).mul (hDDR_cd _))
    refine ((hcomm_sum.add hL_boxR_mem).add htr_pi).congr fun x hx => ?_
    have htr4 := lieDeriv04_trace014 hg hZ1 (fun δ => (hDDR_cd δ).of_le (by simp)) hx α
    dsimp only [trace014] at htr4 ⊢
    have h1 :
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)) -
             lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)))) =
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α))) -
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have h2 :
        (∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ f e * (g x)⁻¹ ρ σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) *
            lieDerivMetric4 Z g x f σ) =
        (∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ f e * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x f σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) :=
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; linarith
  -- Step 5: Combine `waveOp4 g (W · α) = (waveOp4 - trace014 D² W) + trace014 D(ℒ_Z D R) + trace014 D S_rem`
  have htr_Srem_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => trace014 g 4 (covDeriv04 g 5 S_rem) x α) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e _ =>
        (hDS_rem_full f e).smul_smooth (hgi_cd f e)
  refine ((hwave_diff.add htr_LDR_mem).add htr_Srem_mem).congr fun x hx => ?_
  have hLDR_cd : ∀ β : Fin 5 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y β) U := by
    intro β; unfold lieDeriv04
    exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hDR_cd β))).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
        (contDiffOn_pderiv4_top (β j) hU (hZ ρ)).mul (hDR_cd _))
  have hS_cd : ∀ β : Fin 5 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S_rem y β) U := by
    intro β; dsimp only [S_rem]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ρ _ =>
      (hgi_cd μ ρ).mul (((contDiffOn_const.mul (hP_cd _)).mul (hR_cd _)).sub
        ((hB_cd _).mul (hDR_cd _)))
  have hD_add : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew)) x (Fin.cons f (Fin.cons e α)) =
        covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
          (Fin.cons f (Fin.cons e α)) +
        covDeriv04 g 5 S_rem x (Fin.cons f (Fin.cons e α)) := by
    intro f e
    rw [covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => covDeriv04 g 4 (ikW4 g Z ω_skew) y (Fin.cons e α)) =ᶠ[nhds x]
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y (Fin.cons e α) +
          S_rem y (Fin.cons e α)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hDW_split y hy (Fin.cons e α)
    have hd1 : DifferentiableAt ℝ
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y (Fin.cons e α)) x :=
      (((hLDR_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y => S_rem y (Fin.cons e α)) x :=
      (((hS_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_add hd1 hd2 f]
    simp_rw [hDW_split x hx, mul_add, Finset.sum_add_distrib]; ring
  have htr_add :
      trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew))) x α =
        trace014 g 4 (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α +
        trace014 g 4 (covDeriv04 g 5 S_rem) x α := by
    unfold trace014
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hD_add f e]; ring
  linarith


/-! #### Palatini curvature-deformation identity, Ionescu–Klainerman Lemma 2.7, and Proposition 2.9 / `(2.25)` -/

/-- Index type for the `352` 0-jet scalar fields `(W_{abcd}, B_{ab}, Ḃ_{ab}, P_{abc})`. -/
abbrev ikZeroJetIdx4 : Type := ikWaveIdx4 ⊕ ikBaseTransIdx4

/-- 0-jet scalar family `(W, B, Ḃ, P)` used on the RHS of the 0-order transport equations
(Ionescu–Klainerman 2013, Lemma 2.7 & Proposition 2.9). -/
def ikZeroJetField4 (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) :
    ikZeroJetIdx4 → Vec4 → ℝ
  | Sum.inl i => ikWaveField4 g Z ω_skew i
  | Sum.inr b => ikBaseTransField4 g L Z ω_skew b

private lemma mem_ikZeroJet_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikW4 g Z ω_skew x α) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; rw [hα]
  exact IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inl (α 0, α 1, α 2, α 3))

private lemma mem_ikZeroJet_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikB4 g Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b)))

private lemma mem_ikZeroJet_Bdot {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikBdot4 g L Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inl (a, b))))

private lemma mem_ikZeroJet_P {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b c : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikP4 g Z ω_skew x ![a, b, c]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inr (a, b, c))))

private lemma mem_ikZeroJet_Pi {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => lieDerivMetric4 Z g x a b) :=
  ((mem_ikZeroJet_B g L Z ω_skew a b).add (mem_ikZeroJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).1

private lemma mem_ikZeroJet_omega {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ω_skew x a b) :=
  ((mem_ikZeroJet_B g L Z ω_skew a b).sub (mem_ikZeroJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).2

private lemma mem_ikZeroJet_lieDerivR {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (riemannTensor04 g) x α) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hR := fun a b c d => contDiffOn_riemannLow4 hg.open_domain hg.smooth hdet a b c d
  have hgi := fun σ τ => contDiffOn_matrix_inv_entry4 hg.open_domain hg.smooth hdet σ τ
  have hbox : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => boxProdR4 g (ikB4 g Z ω_skew) x α) := by
    unfold boxProdR4
    refine IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
      IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
        (((((mem_ikZeroJet_B g L Z ω_skew (α 0) σ).mul_smooth (hR τ (α 1) (α 2) (α 3))).add
           ((mem_ikZeroJet_B g L Z ω_skew (α 1) σ).mul_smooth (hR (α 0) τ (α 2) (α 3)))).add
          ((mem_ikZeroJet_B g L Z ω_skew (α 2) σ).mul_smooth (hR (α 0) (α 1) τ (α 3)))).add
         ((mem_ikZeroJet_B g L Z ω_skew (α 3) σ).mul_smooth (hR (α 0) (α 1) (α 2) τ))).smul_smooth
          (hgi σ τ)
  refine ((mem_ikZeroJet_W g L Z ω_skew α).add hbox).congr fun x _ => ?_
  dsimp only [ikW4]; ring

private lemma mem_ikFullJet_of_mem_ikZeroJet {U : Set Vec4}
    {g : Sym2Field4} {L Z : VecField4} {ω_skew : Sym2Field4} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew) φ) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) φ := by
  refine IsSmoothLinCombOn.map_basis (fun m => ?_) hφ
  cases m with
  | inl i => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inl (i, none))
  | inr b => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inr (b, none))

private lemma cons_eval1_1 (a b : Fin 4) : (![a, b] : Fin 2 → Fin 4) 1 = b := rfl
private lemma cons_eval2_1 (a b c : Fin 4) : (![a, b, c] : Fin 3 → Fin 4) 1 = b := rfl
private lemma cons_eval2_2 (a b c : Fin 4) : (![a, b, c] : Fin 3 → Fin 4) 2 = c := rfl
private lemma cons_eval3_1 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 1 = b := rfl
private lemma cons_eval3_2 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 2 = c := rfl
private lemma cons_eval3_3 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 3 = d := rfl

/-- Connection deformation 3-tensor `Γ^{(Z)}_{abc} = deformConnLow4 g Z x a b c` as a `Tensor04 3`. -/
def ikGamma4 (g : Sym2Field4) (Z : VecField4) : Tensor04 3 :=
  fun x idx => deformConnLow4 g Z x (idx 0) (idx 1) (idx 2)

/-- Lowered Palatini curvature-deformation identity on any smooth 4D Lorentzian manifold `(U, g)`:
`(D_u Γ^{(Z)})_{abc} - (D_a Γ^{(Z)})_{ubc} = (ℒ_Z R)_{uacb} - ∑_τ R^τ_{bua} π^{(Z)}_{τc}`. -/
private lemma covDeriv_ikGamma4_comm
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    {x : Vec4} (hx : x ∈ U) (u a b c : Fin 4) :
    covDeriv04 g 3 (ikGamma4 g Z) x ![u, a, b, c] -
      covDeriv04 g 3 (ikGamma4 g Z) x ![a, u, b, c] =
    lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b] -
      ∑ τ : Fin 4, riemann4 g x τ b u a * lieDerivMetric4 Z g x τ c := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  let Z_cov : Tensor04 1 := fun y i => covectorLower4 g Z y (i 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U := by
    intro γ; dsimp [Z_cov]; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => (hg.smooth (γ 0) μ).mul (hZ μ)
  let F : Tensor04 2 := covDeriv04 g 1 Z_cov
  have hF_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hZ_cov_cd
  have hF_eq : ∀ y : Vec4, ∀ p q : Fin 4, F y ![p, q] = covDerivCovec4 g Z y p q := by
    intro y p q
    have hc : (![p, q] : Fin 2 → Fin 4) = Fin.cons p ![q] := by ext i; fin_cases i <;> rfl
    dsimp [F]; rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![q] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDF_eq : ∀ y : Vec4, ∀ p q r : Fin 4,
      covDeriv04 g 2 F y ![p, q, r] = covDeriv2Covec4 g Z y p q r := by
    intro y p q r
    have hc : (![p, q, r] : Fin 3 → Fin 4) = Fin.cons p ![q, r] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![q, r] : Fin 2 → Fin 4) 0 τ = ![τ, r] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![q, r] : Fin 2 → Fin 4) 1 τ = ![q, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1]
    simp_rw [hu0, hu1, hF_eq, ← Finset.sum_add_distrib]; rfl
  let RZ : Tensor04 3 := fun y idx =>
    ∑ d : Fin 4, riemannLow4 g y (idx 2) (idx 1) (idx 0) d * Z y d
  have hRlow_cd := fun p q r s => contDiffOn_riemannLow4 hU hg.smooth hdet p q r s
  have hRZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => RZ y γ) U :=
    fun γ => ContDiffOn.sum fun d _ => (hRlow_cd (γ 2) (γ 1) (γ 0) d).mul (hZ d)
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ ρ)))
  have hkost : ∀ y ∈ U, ∀ γ : Fin 3 → Fin 4,
      covDeriv04 g 2 F y γ = RZ y γ + ikGamma4 g Z y γ := by
    intro y hy γ
    have hγ : γ = ![γ 0, γ 1, γ 2] := by ext i; fin_cases i <;> rfl
    rw [hγ, hDF_eq]
    exact general_kostant_second_covDeriv4 hg (fun μ => (hZ μ).of_le (by simp)) hy (γ 0) (γ 1) (γ 2)
  have hΓZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikGamma4 g Z y γ) U :=
    fun γ => ((contDiffOn_covDeriv04 hU hg.smooth hdet hF_cd γ).sub (hRZ_cd γ)).congr
      fun y hy => by linarith [hkost y hy γ]
  have hD_kost : ∀ w v : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 F) x ![w, v, b, c] =
        covDeriv04 g 3 RZ x ![w, v, b, c] + covDeriv04 g 3 (ikGamma4 g Z) x ![w, v, b, c] := by
    intro w v
    have hc4 : (![w, v, b, c] : Fin 4 → Fin 4) = Fin.cons w ![v, b, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc4, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => covDeriv04 g 2 F y ![v, b, c]) =ᶠ[nhds x]
        (fun y => RZ y ![v, b, c] + ikGamma4 g Z y ![v, b, c]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hkost y hy ![v, b, c]
    have hd1 : DifferentiableAt ℝ (fun y => RZ y ![v, b, c]) x :=
      (((hRZ_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z y ![v, b, c]) x :=
      (((hΓZ_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_add hd1 hd2 w]
    simp_rw [hkost x hx, mul_add, Finset.sum_add_distrib]; ring
  -- Covariant Leibniz rule on `RZ y ![v, b, c] = ∑ d, riemannLow4 g y c b v d * Z y d`
  have hD_RZ : ∀ w v : Fin 4,
      covDeriv04 g 3 RZ x ![w, v, b, c] =
        ∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![w, c, b, v, d] * Z x d +
           riemannLow4 g x c b v d * covDerivVecSlot4 g Z x d w) := by
    intro w v
    have hc4 : (![w, v, b, c] : Fin 4 → Fin 4) = Fin.cons w ![v, b, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
    have hu0 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 0 τ = ![τ, b, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 1 τ = ![v, τ, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu2 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 2 τ = ![v, b, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp_rw [hu0, hu1, hu2]
    have hdR : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y c b v d) x := fun d =>
      (((hRlow_cd c b v d).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hdZ : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => Z y d) x := fun d =>
      (((hZ d).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hp_RZ : pderiv4 w (fun y => RZ y ![v, b, c]) x =
        ∑ d : Fin 4, (pderiv4 w (fun y => riemannLow4 g y c b v d) x * Z x d +
          riemannLow4 g x c b v d * pderiv4 w (fun y => Z y d) x) := by
      dsimp only [RZ]
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [pderiv4_sum Finset.univ (fun d _ => (hdR d).fun_mul (hdZ d)) w]
      exact Finset.sum_congr rfl fun d _ => pderiv4_mul (hdR d) (hdZ d) w
    rw [hp_RZ]
    have hDR_exp : ∀ d : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![w, c, b, v, d] =
          pderiv4 w (fun y => riemannLow4 g y c b v d) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ w c * riemannLow4 g x τ b v d +
               christoffel4 g x τ w b * riemannLow4 g x c τ v d +
               christoffel4 g x τ w v * riemannLow4 g x c b τ d +
               christoffel4 g x τ w d * riemannLow4 g x c b v τ) := by
      intro d
      have hc5 : (![w, c, b, v, d] : Fin 5 → Fin 4) = Fin.cons w ![c, b, v, d] := by
        ext i; fin_cases i <;> rfl
      rw [hc5, covDeriv04_cons, Fin.sum_univ_four]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 0 τ) =
          riemannLow4 g x τ b v d := fun _ => rfl
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 1 τ) =
          riemannLow4 g x c τ v d := fun _ => rfl
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 2 τ) =
          riemannLow4 g x c b τ d := fun _ => rfl
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 3 τ) =
          riemannLow4 g x c b v τ := fun _ => rfl
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3]
      unfold riemannTensor04
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [← Finset.sum_add_distrib]
    simp_rw [hDR_exp]
    unfold covDerivVecSlot4
    dsimp only [RZ]
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp only [Fin.sum_univ_four]
    ring
  -- Commutator `(D_u D_a F)_{bc} - (D_a D_u F)_{bc}` from `covDeriv04_comm` (`k = 2`)
  have hcomm_F :
      covDeriv04 g 3 (covDeriv04 g 2 F) x ![u, a, b, c] -
        covDeriv04 g 3 (covDeriv04 g 2 F) x ![a, u, b, c] =
      -∑ τ : Fin 4, (riemann4 g x τ b u a * F x ![τ, c] + riemann4 g x τ c u a * F x ![b, τ]) := by
    have hr := covDeriv04_comm hg (fun γ => (hF_cd γ).of_le (by simp)) hx u a ![b, c]
    have hc1 : Fin.cons u (Fin.cons a ![b, c]) = ![u, a, b, c] := by ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons a (Fin.cons u ![b, c]) = ![a, u, b, c] := by ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_two] at hr
    have hu0 : ∀ τ : Fin 4, Function.update (![b, c] : Fin 2 → Fin 4) 0 τ = ![τ, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![b, c] : Fin 2 → Fin 4) 1 τ = ![b, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1] at hr
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib] at hr
    exact hr
  -- Expand `lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b]` via `lieDeriv04_eq_covDeriv04`
  have hLR_exp :
      lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b] =
        (∑ d : Fin 4, Z x d * covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b]) +
        (∑ d : Fin 4,
          (covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b +
           covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b +
           covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b +
           covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d)) := by
    rw [lieDeriv04_eq_covDeriv04 hg hx ![u, a, c, b]]
    conv_lhs => arg 2; rw [Fin.sum_univ_four]
    have hc5 : ∀ d : Fin 4, Fin.cons d ![u, a, c, b] = ![d, u, a, c, b] := by
      intro d; ext i; fin_cases i <;> rfl
    have h0 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 0 d) =
        riemannLow4 g x d a c b := fun _ => rfl
    have h1 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 1 d) =
        riemannLow4 g x u d c b := fun _ => rfl
    have h2 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 2 d) =
        riemannLow4 g x u a d b := fun _ => rfl
    have h3 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 3 d) =
        riemannLow4 g x u a c d := fun _ => rfl
    simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
    simp_rw [hc5, h0, h1, h2, h3, ← Finset.sum_add_distrib]
  -- Match `DR` terms via 2nd Bianchi (`riemannLow4_bianchi2`) + pair symmetry + skew34
  have hDR_match : ∀ d : Fin 4,
      -(covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
        covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) =
      covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
    intro d
    have hb2 := riemannLow4_bianchi2 hg hx u c b a d
    have hskew : covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, d, u] =
        -covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d] := by
      have hc1 : (![a, c, b, d, u] : Fin 5 → Fin 4) = Fin.cons a ![c, b, d, u] := by
        ext i; fin_cases i <;> rfl
      have hc2 : (![a, c, b, u, d] : Fin 5 → Fin 4) = Fin.cons a ![c, b, u, d] := by
        ext i; fin_cases i <;> rfl
      rw [hc1, hc2, covDeriv04_cons, covDeriv04_cons]
      conv_lhs => rw [Fin.sum_univ_four]
      conv_rhs => rw [Fin.sum_univ_four]
      have hev : (fun y => riemannTensor04 g y ![c, b, d, u]) =ᶠ[nhds x]
          (fun y => -riemannTensor04 g y ![c, b, u, d]) := by
        filter_upwards [hU.mem_nhds hx] with y _
        exact riemannLow4_skew34 g y c b u d
      rw [pderiv4_eq_of_eventuallyEq hev a, pderiv4_neg a]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 0 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 0 τ) :=
        fun τ => riemannLow4_skew34 g x τ b u d
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 1 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 1 τ) :=
        fun τ => riemannLow4_skew34 g x c τ u d
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 2 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 3 τ) :=
        fun τ => riemannLow4_skew34 g x c b u τ
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 3 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 2 τ) :=
        fun τ => riemannLow4_skew34 g x c b τ d
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3, mul_neg, Finset.sum_neg_distrib]; ring
    have hps : covDeriv04 g 4 (riemannTensor04 g) x ![d, c, b, u, a] =
        covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
      have hc1 : (![d, c, b, u, a] : Fin 5 → Fin 4) = Fin.cons d ![c, b, u, a] := by
        ext i; fin_cases i <;> rfl
      have hc2 : (![d, u, a, c, b] : Fin 5 → Fin 4) = Fin.cons d ![u, a, c, b] := by
        ext i; fin_cases i <;> rfl
      rw [hc1, hc2, covDeriv04_cons, covDeriv04_cons]
      conv_lhs => rw [Fin.sum_univ_four]
      conv_rhs => rw [Fin.sum_univ_four]
      have hev : (fun y => riemannTensor04 g y ![c, b, u, a]) =ᶠ[nhds x]
          (fun y => riemannTensor04 g y ![u, a, c, b]) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact riemannLow4_pair_symm hg hy u a c b
      rw [pderiv4_eq_of_eventuallyEq hev d]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 0 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 2 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u a τ b
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 1 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 3 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u a c τ
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 2 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 0 τ) :=
        fun τ => riemannLow4_pair_symm hg hx τ a c b
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 3 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 1 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u τ c b
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3]; ring
    linarith
  have hR_slot_u : ∀ d : Fin 4, -riemannLow4 g x c b a d = riemannLow4 g x d a c b := fun d => by
    rw [riemannLow4_pair_symm hg hx a d c b, riemannLow4_skew12 hg hx a d c b]
  have hR_slot_a : ∀ d : Fin 4, riemannLow4 g x c b u d = riemannLow4 g x u d c b :=
    fun d => riemannLow4_pair_symm hg hx u d c b
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hslot_c :
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b) =
        ∑ τ : Fin 4, riemann4 g x τ b u a * F x ![c, τ] := by
    have hraise := fun d => covDerivVecSlot4_eq_raise_covDerivCovec4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx d c
    simp_rw [hraise, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [riemann4_eq_inv_mul_riemannLow4 hg hx τ b u a, hF_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [his d τ, riemannLow4_pair_symm hg hx u a d b]; ring
  have hslot_b :
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d) =
        -∑ τ : Fin 4, riemann4 g x τ c u a * F x ![b, τ] := by
    have hraise := fun d => covDerivVecSlot4_eq_raise_covDerivCovec4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx d b
    simp_rw [hraise, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [riemann4_eq_inv_mul_riemannLow4 hg hx τ c u a, hF_eq, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hR : riemannLow4 g x u a c d = -riemannLow4 g x d c u a := by
      rw [riemannLow4_skew34 g x u a d c, riemannLow4_pair_symm hg hx d c u a]
    rw [his d τ, hR]; ring
  have hπ_F : ∀ τ : Fin 4, lieDerivMetric4 Z g x τ c = F x ![τ, c] + F x ![c, τ] := fun τ => by
    rw [hF_eq, hF_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx τ c).symm
  have h1 := hD_kost u a
  have h2 := hD_kost a u
  rw [hD_RZ u a] at h1
  rw [hD_RZ a u] at h2
  have hdiff :
      covDeriv04 g 3 (ikGamma4 g Z) x ![u, a, b, c] -
        covDeriv04 g 3 (ikGamma4 g Z) x ![a, u, b, c] =
      (covDeriv04 g 3 (covDeriv04 g 2 F) x ![u, a, b, c] -
        covDeriv04 g 3 (covDeriv04 g 2 F) x ![a, u, b, c]) -
      (∑ d : Fin 4,
        (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
          covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) -
      (∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) +
      (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) := by
    have hcomb :
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] * Z x d +
            riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u)) -
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d] * Z x d +
            riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a)) =
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
            covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) +
        (∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) -
        (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  rw [hdiff, hcomm_F, hLR_exp]
  simp_rw [hπ_F]
  have hZ_sum :
      -(∑ d : Fin 4,
        (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
          covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) =
      ∑ d : Fin 4, Z x d * covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hDR_match d]; ring
  have hu_sum :
      -(∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) =
      ∑ d : Fin 4, covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hR_slot_u d]; ring
  have ha_sum :
      (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) =
      ∑ d : Fin 4, covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b :=
    Finset.sum_congr rfl fun d _ => by rw [hR_slot_a d]; ring
  have hsplit_rhs :
      (∑ d : Fin 4,
        (covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b +
         covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b +
         covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b +
         covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d)) =
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_rhs, hslot_c, hslot_b]
  have hsub_eq : ∀ A B C D : ℝ, A - B - C + D = A + (-B) + (-C) + D := by intros; ring
  rw [hsub_eq, hZ_sum, hu_sum, ha_sum]
  simp only [Fin.sum_univ_four]; ring

/-- First orthogonality identity `(2.10)` of Ionescu–Klainerman Lemma 2.6:
`∑_μ L^μ P_{αβμ} = 0` on `U` whenever `∑_μ L^μ π_{αμ} = 0` on `U` and `ω_skew` satisfies `(2.9)`. -/
private lemma ik_lemma_2_6_P_orthogonality
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {L Z : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y μ) U)
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (h28 : ∀ y ∈ U, ∀ α : Fin 4, ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y α μ = 0)
    (hω_transport : ∀ y ∈ U, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L y) ω_skew y α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z g y α ρ * covDerivVecSlot4 g L y ρ β -
           lieDerivMetric4 Z g y β ρ * covDerivVecSlot4 g L y ρ α))
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    ∑ μ : Fin 4, L x μ * ikP4 g Z ω_skew x ![α, β, μ] = 0 := by
  have hU := hg.open_domain
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ_cd ρ)))
  have hL_Dπ : ∀ u v : Fin 4,
      ∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![v, μ]) =
        -∑ μ : Fin 4, lieDerivMetric4 Z g x v μ * covDerivVecSlot4 g L x μ u := by
    intro u v
    have hd0 : pderiv4 u (fun y => ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y v μ) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y v μ) =ᶠ[nhds x]
          fun _ => 0 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact h28 y hy v
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
    have hdL : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => L y μ) x := fun μ =>
      (((hL_cd μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hdπ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => lieDerivMetric4 Z g y v μ) x := fun μ =>
      (((hπ_cd v μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_sum Finset.univ (fun μ _ => (hdL μ).fun_mul (hdπ μ)) u] at hd0
    have hexp_p : (∑ μ : Fin 4, pderiv4 u (fun y => L y μ * lieDerivMetric4 Z g y v μ) x) =
        ∑ μ : Fin 4, (pderiv4 u (fun y => L y μ) x * lieDerivMetric4 Z g x v μ +
          L x μ * pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hdL μ) (hdπ μ) u
    rw [hexp_p] at hd0
    have hexp_Dπ : ∀ μ : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![v, μ]) =
          pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ +
               christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ) := by
      intro μ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![v, μ] : Fin 2 → Fin 4) 0 τ = ![τ, μ] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![v, μ] : Fin 2 → Fin 4) 1 τ = ![v, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
    simp_rw [hexp_Dπ]
    have hcs : ∀ τ σ : Fin 4, christoffel4 g x τ u σ = christoffel4 g x τ σ u :=
      fun τ σ => christoffel4_symm_on hU (fun z hz => (hg.lorentzian z hz).symm) hx τ u σ
    have hτ_zero : ∀ τ : Fin 4, ∑ μ : Fin 4, L x μ * lieDerivMetric4 Z g x τ μ = 0 :=
      fun τ => h28 x hx τ
    have hkill_τ :
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ) = 0 := by
      trans (∑ τ : Fin 4, christoffel4 g x τ u v *
        (∑ μ : Fin 4, L x μ * lieDerivMetric4 Z g x τ μ))
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun μ _ => by ring
      · simp_rw [hτ_zero, mul_zero, Finset.sum_const_zero]
    unfold covDerivVecSlot4
    have hsplit_lhs :
        (∑ μ : Fin 4, L x μ *
          (pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ +
               christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ))) =
        (∑ μ : Fin 4, L x μ * pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x) -
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ) -
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_lhs, hkill_τ, sub_zero]
    simp only [Fin.sum_univ_four] at hd0 ⊢
    linarith
  have hL_Dω :
      (∑ μ : Fin 4, L x μ *
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β])) =
      covDerivSym2Along4 g (L x) ω_skew x α β := by
    unfold covDerivSym2Along4
    have hexp : ∀ μ : Fin 4,
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β]) =
          pderiv4 μ (fun y => ω_skew y α β) x -
            ∑ τ : Fin 4, (christoffel4 g x τ μ α * ω_skew x τ β +
              christoffel4 g x τ μ β * ω_skew x α τ) := by
      intro μ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
    simp_rw [hexp]; simp only [Fin.sum_univ_four]; ring
  have hsplit_P :
      (∑ μ : Fin 4, L x μ * ikP4 g Z ω_skew x ![α, β, μ]) =
        (∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons α ![β, μ])) -
        (∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ])) -
        (∑ μ : Fin 4, L x μ *
          covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β])) := by
    unfold ikP4
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_P, hL_Dπ α β, hL_Dπ β α, hL_Dω, hω_transport x hx α β]
  simp only [Fin.sum_univ_four]; ring

/-- **Ionescu–Klainerman Lemma 2.7** (`J. Amer. Math. Soc.` 26 (2013), §2.1, eqs. `(2.12)`–`(2.13)`):
along the transverse geodesic flow `L`, each base transport scalar `φ ∈ (B_{ab}, Ḃ_{ab}, P_{abm})`
satisfies `dirDeriv4 φ · (L ·) ∈ ℳ(W, B, Ḃ, P)` (`0`-jet linear combinations only, with no `∂B, ∂Ḃ, ∂P, ∂W`). -/
private lemma ik_lemma_2_7_transport
    {W_amb V_f W_neg W_loc : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_time : ∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q))
    (hZ_time : ∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hω_time : ∀ q ∈ W_loc, ∀ t : ℝ, ∀ α β : Fin 4,
      ω_skew (spacetimePoint4 t q) α β = ω_skew (spacetimePoint4 0 q) α β)
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x)
    (hω_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew x α β = 0)
    (hω_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (htransport_zero : ∀ (m : ℕ) (u : Fin m → Vec4 → ℝ) (A : Vec4 → Fin m → Fin m → ℝ),
      (∀ i : Fin m, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
      (∀ i : Fin m, ∀ q ∈ W_loc, ∀ t : ℝ,
        u i (spacetimePoint4 t q) = u i (spacetimePoint4 0 q)) →
      (∀ i j : Fin m, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin m, u i x = 0) →
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m,
        dirDeriv4 (u i) x (L x) = ∑ j : Fin m, A x i j * u j x) →
      ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin m, u i x = 0)
    (b_idx : ikBaseTransIdx4) :
    IsSmoothLinCombOn (stationaryCylinder4 W_loc)
      (ikZeroJetField4 g L Z_ext ω_skew)
      (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b_idx) x (L x)) := by
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  have hΓ_cd := fun τ u v => contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ u v
  have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU_loc hg_loc.smooth hdet_loc p q
  have hRlow_cd := fun p q r s => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc p q r s
  have hR4_cd : ∀ τ p q r : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x τ p q r) U_loc := by
    intro τ p q r
    refine (ContDiffOn.sum (s := Finset.univ) fun s _ =>
      (hgi_cd τ s).mul (hRlow_cd s p q r)).congr fun x hx =>
      riemann4_eq_inv_mul_riemannLow4 hg_loc hx τ p q r
  have hDL_cd : ∀ ρ u : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVecSlot4 g L x ρ u) U_loc := by
    intro ρ u; unfold covDerivVecSlot4
    exact (contDiffOn_pderiv4_top u hU_loc (hL_cd ρ)).add
      (ContDiffOn.sum fun τ _ => (hΓ_cd ρ u τ).mul (hL_cd τ))
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z_ext g y p q) U_loc := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul (contDiffOn_pderiv4_top p hU_loc (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul (contDiffOn_pderiv4_top q hU_loc (hZ_cd ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z_ext ω_skew y γ) U_loc :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω_cd (γ 0) (γ 1)))
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hω_cd (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  obtain ⟨_, h28, _⟩ := ik_lemma_2_6_orthogonality hW_amb hV_f hW_loc hV_f_sub hW_loc_sub
    hg hT_kill hf_cd hf_stat hsub_neg hZ_kill hL_cd hZ_cd hω_cd hL_time hZ_time hω_time
    hL_geod hZ_agree hω_agree hZ_jacobi hω_transport htransport_zero
  have h210_P : ∀ x ∈ U_loc, ∀ α β : Fin 4,
      ∑ μ : Fin 4, L x μ * ikP4 g Z_ext ω_skew x ![α, β, μ] = 0 :=
    fun x hx α β => ik_lemma_2_6_P_orthogonality hg_loc hL_cd hZ_cd h28 hω_transport hx α β
  -- Branch 1 helper: `dirDeriv4 (B_{ab}) (L ·) ∈ ℳ(W, B, Ḃ, P)` (needed in both B and Ḃ branches)
  have hdir_B : ∀ a b : Fin 4,
      IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (fun y => ikB4 g Z_ext ω_skew y ![a, b]) x (L x)) := by
    intro a b
    have hchr : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          ((L x ρ * christoffel4 g x τ ρ a) * ikB4 g Z_ext ω_skew x ![τ, b] +
           (L x ρ * christoffel4 g x τ ρ b) * ikB4 g Z_ext ω_skew x ![a, τ])) :=
      IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          ((mem_ikZeroJet_B g L Z_ext ω_skew τ b).smul_smooth ((hL_cd ρ).mul (hΓ_cd τ ρ a))).add
          ((mem_ikZeroJet_B g L Z_ext ω_skew a τ).smul_smooth ((hL_cd ρ).mul (hΓ_cd τ ρ b)))
    refine ((mem_ikZeroJet_Bdot g L Z_ext ω_skew a b).add hchr).congr fun x _ => ?_
    unfold ikBdot4 dirDeriv4
    have hexp : ∀ ρ : Fin 4,
        covDeriv04 g 2 (ikB4 g Z_ext ω_skew) x (Fin.cons ρ ![a, b]) =
          pderiv4 ρ (fun y => ikB4 g Z_ext ω_skew y ![a, b]) x -
            ∑ τ : Fin 4, (christoffel4 g x τ ρ a * ikB4 g Z_ext ω_skew x ![τ, b] +
              christoffel4 g x τ ρ b * ikB4 g Z_ext ω_skew x ![a, τ]) := by
      intro ρ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
    simp_rw [hexp]
    simp only [Fin.sum_univ_four]; ring
  -- Symmetry of `D_u π_{p, q} = D_u π_{q, p}` on `U_loc`
  have hDπ_sym : ∀ y ∈ U_loc, ∀ u p q : Fin 4,
      covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![p, q]) =
        covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![q, p]) := by
    intro y hy u p q
    rw [covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_two]
    have hπ_s : ∀ z ∈ U_loc, ∀ r s : Fin 4, lieDerivMetric4 Z_ext g z r s = lieDerivMetric4 Z_ext g z s r := by
      intro z hz r s
      have hr := (ikPi4_and_omega_from_ikB4 (Z := Z_ext) hg_loc hω_skew hz r s).1
      have hs := (ikPi4_and_omega_from_ikB4 (Z := Z_ext) hg_loc hω_skew hz s r).1
      linarith
    have hev : (fun z => ikPi4 g Z_ext z ![p, q]) =ᶠ[nhds y] (fun z => ikPi4 g Z_ext z ![q, p]) := by
      filter_upwards [hU_loc.mem_nhds hy] with z hz
      exact hπ_s z hz p q
    rw [pderiv4_eq_of_eventuallyEq hev u]
    have hu0 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 0 τ = ![τ, s] := by
      intro r s τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 1 τ = ![r, τ] := by
      intro r s τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1]
    simp_rw [hu0, hu1]
    dsimp [ikPi4]
    have hs1 : ∀ τ : Fin 4, lieDerivMetric4 Z_ext g y τ p = lieDerivMetric4 Z_ext g y p τ :=
      fun τ => hπ_s y hy τ p
    have hs2 : ∀ τ : Fin 4, lieDerivMetric4 Z_ext g y q τ = lieDerivMetric4 Z_ext g y τ q :=
      fun τ => hπ_s y hy q τ
    simp_rw [hs1, hs2]; ring
  have hΓ_expand : ∀ y ∈ U_loc, ∀ u v w : Fin 4,
      ikGamma4 g Z_ext y ![u, v, w] =
        (1 / 2 : ℝ) *
          (covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![v, w]) +
           covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons v ![u, w]) -
           covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons w ![u, v])) :=
    fun _ _ _ _ _ => rfl
  have hΓZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikGamma4 g Z_ext y γ) U_loc := by
    intro γ
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (V := ikPi4 g Z_ext)
      (fun δ => hπ_cd (δ 0) (δ 1))
    refine ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      (((hDπ (Fin.cons (γ 0) ![γ 1, γ 2])).add (hDπ (Fin.cons (γ 1) ![γ 0, γ 2]))).sub
        (hDπ (Fin.cons (γ 2) ![γ 0, γ 1])))).congr fun y hy => ?_
    have hγ : γ = ![γ 0, γ 1, γ 2] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hγ]
    exact hΓ_expand y hy (γ 0) (γ 1) (γ 2)
  rcases b_idx with ⟨a, b⟩ | ⟨⟨a, b⟩ | ⟨a, b, m⟩⟩
  · -- Case 1: `B_{ab}`
    exact hdir_B a b
  · -- Case 2 (`(2.12)`): `Ḃ_{ab}`
    -- Decomposition `ikBdot4 y ![a, b] = ½ T_π(y) + ½ T_ω(y)` on `U_loc`
    let T_π : Tensor04 2 := fun y idx =>
      ∑ n : Fin 4, L y n * covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, idx 0, idx 1]
    let T_ω : Vec4 → ℝ := fun y =>
      ∑ r : Fin 4,
        (lieDerivMetric4 Z_ext g y a r * covDerivVecSlot4 g L y r b -
         lieDerivMetric4 Z_ext g y b r * covDerivVecSlot4 g L y r a)
    have hDπ_cd : ∀ γ : Fin 3 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y γ) U_loc :=
      contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (fun δ => hπ_cd (δ 0) (δ 1))
    have hT_π_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T_π y γ) U_loc :=
      fun γ => ContDiffOn.sum fun n _ => (hL_cd n).mul (hDπ_cd ![n, γ 0, γ 1])
    have hT_ω_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_ω U_loc :=
      ContDiffOn.sum fun r _ =>
        ((hπ_cd a r).mul (hDL_cd r b)).sub ((hπ_cd b r).mul (hDL_cd r a))
    have hBdot_split : ∀ y ∈ U_loc, ∀ u v : Fin 4,
        ikBdot4 g L Z_ext ω_skew y ![u, v] =
          (1 / 2 : ℝ) * T_π y ![u, v] +
          (1 / 2 : ℝ) *
            ∑ r : Fin 4,
              (lieDerivMetric4 Z_ext g y u r * covDerivVecSlot4 g L y r v -
               lieDerivMetric4 Z_ext g y v r * covDerivVecSlot4 g L y r u) := by
      intro y hy u v
      unfold ikBdot4
      have hDB : ∀ n : Fin 4,
          covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![u, v]) =
            (1 / 2 : ℝ) * covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, u, v] +
            (1 / 2 : ℝ) *
              (pderiv4 n (fun z => ω_skew z u v) y -
                ∑ τ : Fin 4, (christoffel4 g y τ n u * ω_skew y τ v +
                  christoffel4 g y τ n v * ω_skew y u τ)) := by
        intro n
        have hc3 : (![n, u, v] : Fin 3 → Fin 4) = Fin.cons n ![u, v] := by
          ext i; fin_cases i <;> rfl
        rw [hc3, covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_two]
        have hu0 : ∀ τ : Fin 4, Function.update (![u, v] : Fin 2 → Fin 4) 0 τ = ![τ, v] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ τ : Fin 4, Function.update (![u, v] : Fin 2 → Fin 4) 1 τ = ![u, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1]
        simp_rw [hu0, hu1]
        have hd1 : DifferentiableAt ℝ (fun z => lieDerivMetric4 Z_ext g z u v) y :=
          (((hπ_cd u v).contDiffAt (hU_loc.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (fun z => ω_skew z u v) y :=
          (((hω_cd u v).contDiffAt (hU_loc.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
        have hfnB : (fun z => ikB4 g Z_ext ω_skew z ![u, v]) =
            (fun z => (1 / 2 : ℝ) * (lieDerivMetric4 Z_ext g z u v + ω_skew z u v)) := rfl
        have hfnπ : (fun z => ikPi4 g Z_ext z ![u, v]) =
            (fun z => lieDerivMetric4 Z_ext g z u v) := rfl
        rw [hfnB, hfnπ, pderiv4_const_mul (hd1.fun_add hd2) (1 / 2 : ℝ) n, pderiv4_add hd1 hd2 n]
        unfold ikB4 ikPi4
        have huv2 : ∀ (p q : Fin 4), (![p, q] : Fin 2 → Fin 4) 0 = p ∧ (![p, q] : Fin 2 → Fin 4) 1 = q :=
          fun _ _ => ⟨rfl, rfl⟩
        simp only [Fin.sum_univ_four]
        rw [(huv2 0 v).1, (huv2 0 v).2, (huv2 1 v).1, (huv2 1 v).2,
            (huv2 2 v).1, (huv2 2 v).2, (huv2 3 v).1, (huv2 3 v).2,
            (huv2 u 0).1, (huv2 u 0).2, (huv2 u 1).1, (huv2 u 1).2,
            (huv2 u 2).1, (huv2 u 2).2, (huv2 u 3).1, (huv2 u 3).2]
        ring
      simp_rw [hDB]
      have hω_tr := hω_transport y hy u v
      unfold covDerivSym2Along4 at hω_tr
      dsimp only [T_π]
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      have hcomb :
          (∑ ρ : Fin 4, L y ρ *
            ((1 / 2 : ℝ) * covDeriv04 g 2 (ikPi4 g Z_ext) y ![ρ, u, v] +
             (1 / 2 : ℝ) *
              (pderiv4 ρ (fun z => ω_skew z u v) y -
                ∑ τ : Fin 4, (christoffel4 g y τ ρ u * ω_skew y τ v +
                  christoffel4 g y τ ρ v * ω_skew y u τ)))) =
          (1 / 2 : ℝ) * (∑ ρ : Fin 4, L y ρ * covDeriv04 g 2 (ikPi4 g Z_ext) y ![ρ, u, v]) +
          (1 / 2 : ℝ) *
            ((∑ ρ : Fin 4, L y ρ * pderiv4 ρ (fun z => ω_skew z u v) y) -
             (∑ ρ : Fin 4, L y ρ *
              ∑ τ : Fin 4, (christoffel4 g y τ ρ u * ω_skew y τ v +
                christoffel4 g y τ ρ v * ω_skew y u τ))) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb, hω_tr]
    -- `T_π y ![u, v] ∈ ℳ(ikZeroJetField4)` (`2 Ḃ_{uv} - T_ω_{uv}`)
    have hT_π_mem : ∀ u v : Fin 4,
        IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew) (fun x => T_π x ![u, v]) := by
      intro u v
      have h1 := (mem_ikZeroJet_Bdot (U := U_loc) g L Z_ext ω_skew u v).smul_smooth
        (contDiffOn_const (c := (2 : ℝ)))
      have h2 : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ r : Fin 4,
            (covDerivVecSlot4 g L x r v * lieDerivMetric4 Z_ext g x u r -
             covDerivVecSlot4 g L x r u * lieDerivMetric4 Z_ext g x v r)) :=
        IsSmoothLinCombOn.sum Finset.univ fun r _ =>
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew u r).smul_smooth (hDL_cd r v)).sub
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew v r).smul_smooth (hDL_cd r u))
      refine (h1.sub h2).congr fun x hx => ?_
      have hs := hBdot_split x hx u v
      have hmul :
          (∑ r : Fin 4,
            (lieDerivMetric4 Z_ext g x u r * covDerivVecSlot4 g L x r v -
             lieDerivMetric4 Z_ext g x v r * covDerivVecSlot4 g L x r u)) =
          (∑ r : Fin 4,
            (covDerivVecSlot4 g L x r v * lieDerivMetric4 Z_ext g x u r -
             covDerivVecSlot4 g L x r u * lieDerivMetric4 Z_ext g x v r)) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [hmul] at hs; linarith
    -- `dirDeriv4 (lieDerivMetric4 Z_ext g · u r) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_π : ∀ u r : Fin 4,
        IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => dirDeriv4 (fun y => lieDerivMetric4 Z_ext g y u r) x (L x)) := by
      intro u r
      refine ((hdir_B u r).add (hdir_B r u)).congr fun x hx => ?_
      unfold dirDeriv4
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hev : (fun y => lieDerivMetric4 Z_ext g y u r) =ᶠ[nhds x]
          (fun y => ikB4 g Z_ext ω_skew y ![u, r] + ikB4 g Z_ext ω_skew y ![r, u]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact (ikPi4_and_omega_from_ikB4 hg_loc hω_skew hy u r).1
      have hd1 : DifferentiableAt ℝ (fun y => ikB4 g Z_ext ω_skew y ![u, r]) x :=
        (((hB_cd ![u, r]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => ikB4 g Z_ext ω_skew y ![r, u]) x :=
        (((hB_cd ![r, u]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev ρ, pderiv4_add hd1 hd2 ρ]; ring
    -- `dirDeriv4 T_ω · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_Tω : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 T_ω x (L x)) := by
      have hDL_dir_cd : ∀ r u : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dirDeriv4 (fun y => covDerivVecSlot4 g L y r u) x (L x)) U_loc :=
        fun r u => ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hDL_cd r u))
      refine (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        ((((hdir_π a r).mul_smooth (hDL_cd r b)).add
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew a r).mul_smooth (hDL_dir_cd r b))).sub
         (((hdir_π b r).mul_smooth (hDL_cd r a)).add
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew b r).mul_smooth (hDL_dir_cd r a))))).congr
        fun x hx => ?_
      unfold dirDeriv4
      have hd_π : ∀ u r : Fin 4, DifferentiableAt ℝ (fun y => lieDerivMetric4 Z_ext g y u r) x :=
        fun u r => (((hπ_cd u r).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd_DL : ∀ r u : Fin 4, DifferentiableAt ℝ (fun y => covDerivVecSlot4 g L y r u) x :=
        fun r u => (((hDL_cd r u).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hp_Tω : ∀ ρ : Fin 4,
          pderiv4 ρ T_ω x =
            ∑ r : Fin 4,
              ((pderiv4 ρ (fun y => lieDerivMetric4 Z_ext g y a r) x * covDerivVecSlot4 g L x r b +
                lieDerivMetric4 Z_ext g x a r * pderiv4 ρ (fun y => covDerivVecSlot4 g L y r b) x) -
               (pderiv4 ρ (fun y => lieDerivMetric4 Z_ext g y b r) x * covDerivVecSlot4 g L x r a +
                lieDerivMetric4 Z_ext g x b r * pderiv4 ρ (fun y => covDerivVecSlot4 g L y r a) x)) := by
        intro ρ; dsimp [T_ω]
        rw [pderiv4_sum Finset.univ (fun r _ =>
          ((hd_π a r).fun_mul (hd_DL r b)).fun_sub ((hd_π b r).fun_mul (hd_DL r a))) ρ]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pderiv4_sub ((hd_π a r).fun_mul (hd_DL r b)) ((hd_π b r).fun_mul (hd_DL r a)) ρ,
            pderiv4_mul (hd_π a r) (hd_DL r b) ρ, pderiv4_mul (hd_π b r) (hd_DL r a) ρ]
      simp_rw [hp_Tω]
      simp only [Fin.sum_univ_four]; ring
    -- First-order decomposition `(D_n π)_{ab} = Γ_{anb} + Γ_{bna}` on `U_loc`
    have hDπ_eq_Γ : ∀ y ∈ U_loc, ∀ n u v : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, u, v] =
          ikGamma4 g Z_ext y ![u, n, v] + ikGamma4 g Z_ext y ![v, n, u] := by
      intro y hy n u v
      have hc : (![n, u, v] : Fin 3 → Fin 4) = Fin.cons n ![u, v] := by ext i; fin_cases i <;> rfl
      rw [hc, hΓ_expand y hy u n v, hΓ_expand y hy v n u]
      have hs1 := hDπ_sym y hy n v u
      have hs2 := hDπ_sym y hy v n u
      have hs3 := hDπ_sym y hy u v n
      linarith
    -- Vanishing `∑_{m, n} L^m L^n Γ^{(Z)}_{mnc} = 0` on `U_loc` from `hZ_jacobi` + `general_kostant`
    have hLL_Γ_zero : ∀ y ∈ U_loc, ∀ c : Fin 4,
        ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * ikGamma4 g Z_ext y ![m, n, c] = 0 := by
      intro y hy c
      have hjac := hZ_jacobi y hy c
      have hkost_mn : ∀ m n : Fin 4,
          covDeriv2Covec4 g Z_ext y m n c =
            (∑ ρ : Fin 4, riemannLow4 g y c n m ρ * Z_ext y ρ) + ikGamma4 g Z_ext y ![m, n, c] :=
        fun m n => general_kostant_second_covDeriv4 hg_loc
          (fun μ => (hZ_cd μ).of_le (by simp)) hy m n c
      simp_rw [hkost_mn] at hjac
      have hsplit :
          (∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n *
            ((∑ ρ : Fin 4, riemannLow4 g y c n m ρ * Z_ext y ρ) + ikGamma4 g Z_ext y ![m, n, c])) =
          (∑ m : Fin 4, ∑ n : Fin 4, ∑ ρ : Fin 4,
            L y m * L y n * riemannLow4 g y c n m ρ * Z_ext y ρ) +
          (∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * ikGamma4 g Z_ext y ![m, n, c]) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => by ring
      rw [hsplit] at hjac; linarith
    -- Contraction `∑_n L^n Γ^{(Z)}_{mnc} = Ḃ_{mc}` on `U_loc` from `deformConnLow4_sub_covDeriv_ikB4` + `h210_P`
    have hL_Γ_eq_Bdot : ∀ y ∈ U_loc, ∀ m c : Fin 4,
        ∑ n : Fin 4, L y n * ikGamma4 g Z_ext y ![m, n, c] =
          ikBdot4 g L Z_ext ω_skew y ![m, c] := by
      intro y hy m c
      have hsub : ∀ n : Fin 4,
          ikGamma4 g Z_ext y ![m, n, c] =
            covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c]) +
            (1 / 2 : ℝ) * ikP4 g Z_ext ω_skew y ![m, c, n] := by
        intro n
        have hd := deformConnLow4_sub_covDeriv_ikB4 hg_loc hZ_cd hω_cd hy m n c
        have hc3 : (![n, m, c] : Fin 3 → Fin 4) = Fin.cons n ![m, c] := by ext i; fin_cases i <;> rfl
        rw [hc3] at hd
        change ikGamma4 g Z_ext y ![m, n, c] - _ = _ at hd
        linarith
      simp_rw [hsub]
      have hP0 := h210_P y hy m c
      unfold ikBdot4
      have hcomb :
          (∑ n : Fin 4, L y n *
            (covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c]) +
             (1 / 2 : ℝ) * ikP4 g Z_ext ω_skew y ![m, c, n])) =
          (∑ n : Fin 4, L y n * covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c])) +
          (1 / 2 : ℝ) * (∑ n : Fin 4, L y n * ikP4 g Z_ext ω_skew y ![m, c, n]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb, hP0]; ring
    -- Differentiating `∑_{m, n} L^m L^n Γ^{(Z)}_{mnc} = 0` in `u` gives `-2 ∑_m (D_u L)^m Ḃ_{mc}`
    have hLL_DΓ : ∀ x ∈ U_loc, ∀ u c : Fin 4,
        ∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
          covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] =
        -2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m u * ikBdot4 g L Z_ext ω_skew x ![m, c] := by
      intro x hx u c
      let S_c : Tensor04 2 := fun y idx => ikGamma4 g Z_ext y ![idx 0, idx 1, c]
      have hSc_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S_c y γ) U_loc :=
        fun γ => (hΓZ_cd ![γ 0, γ 1, c]).of_le (by simp)
      have hd0 : pderiv4 u (fun y => ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * S_c y ![m, n]) x = 0 := by
        have hev : (fun y => ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * S_c y ![m, n]) =ᶠ[nhds x]
            fun _ => 0 := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact hLL_Γ_zero y hy c
        rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      rw [pderiv4_double_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp)) hSc_cd hx u] at hd0
      -- Relate `covDeriv04 g 2 S_c x ![u, m, n]` to `covDeriv04 g 3 (ikGamma4 ...) x ![u, m, n, c]`
      have hDSc : ∀ m n : Fin 4,
          covDeriv04 g 2 S_c x ![u, m, n] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] +
              ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ] := by
        intro m n
        have hc3 : (![u, m, n] : Fin 3 → Fin 4) = Fin.cons u ![m, n] := by ext i; fin_cases i <;> rfl
        have hc4 : (![u, m, n, c] : Fin 4 → Fin 4) = Fin.cons u ![m, n, c] := by
          ext i; fin_cases i <;> rfl
        rw [hc3, hc4, covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_three]
        have hu20 : ∀ τ : Fin 4, Function.update (![m, n] : Fin 2 → Fin 4) 0 τ = ![τ, n] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu21 : ∀ τ : Fin 4, Function.update (![m, n] : Fin 2 → Fin 4) 1 τ = ![m, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu30 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 0 τ = ![τ, n, c] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu31 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 1 τ = ![m, τ, c] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu32 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 2 τ = ![m, n, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1, cons_eval2_1, cons_eval2_2]
        simp_rw [hu20, hu21, hu30, hu31, hu32]
        dsimp [S_c]
        simp only [Fin.sum_univ_four]; ring
      simp_rw [hDSc] at hd0
      have hkill_c :
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ u c *
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n * ikGamma4 g Z_ext x ![m, n, τ]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [hLL_Γ_zero x hx, mul_zero, Finset.sum_const_zero]
      have hΓ_sym12 : ∀ m n : Fin 4, S_c x ![m, n] = ikGamma4 g Z_ext x ![m, n, c] ∧
          ikGamma4 g Z_ext x ![n, m, c] = ikGamma4 g Z_ext x ![m, n, c] := by
        intro m n
        refine ⟨rfl, ?_⟩
        rw [hΓ_expand x hx n m c, hΓ_expand x hx m n c, hDπ_sym x hx c n m]; ring
      have hL_Bdot : ∀ m : Fin 4,
          (∑ n : Fin 4, L x n * S_c x ![m, n]) = ikBdot4 g L Z_ext ω_skew x ![m, c] ∧
          (∑ n : Fin 4, L x n * S_c x ![n, m]) = ikBdot4 g L Z_ext ω_skew x ![m, c] := by
        intro m
        refine ⟨hL_Γ_eq_Bdot x hx m c, ?_⟩
        rw [← hL_Γ_eq_Bdot x hx m c]
        exact Finset.sum_congr rfl fun n _ => by
          dsimp [S_c]
          rw [(hΓ_sym12 m n).2]
      have hcomb_hd0 :
          (∑ m : Fin 4, ∑ n : Fin 4,
            (covDerivVecSlot4 g L x m u * L x n * S_c x ![m, n] +
             L x m * covDerivVecSlot4 g L x n u * S_c x ![m, n] +
             L x m * L x n *
              (covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] +
                ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]))) =
          (∑ m : Fin 4, covDerivVecSlot4 g L x m u * (∑ n : Fin 4, L x n * S_c x ![m, n])) +
          (∑ n : Fin 4, covDerivVecSlot4 g L x n u * (∑ m : Fin 4, L x m * S_c x ![m, n])) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c]) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb_hd0, hkill_c, add_zero] at hd0
      have hs1 : (∑ m : Fin 4, covDerivVecSlot4 g L x m u * (∑ n : Fin 4, L x n * S_c x ![m, n])) =
          ∑ m : Fin 4, covDerivVecSlot4 g L x m u * ikBdot4 g L Z_ext ω_skew x ![m, c] :=
        Finset.sum_congr rfl fun m _ => by rw [(hL_Bdot m).1]
      have hs2 : (∑ n : Fin 4, covDerivVecSlot4 g L x n u * (∑ m : Fin 4, L x m * S_c x ![m, n])) =
          ∑ n : Fin 4, covDerivVecSlot4 g L x n u * ikBdot4 g L Z_ext ω_skew x ![n, c] :=
        Finset.sum_congr rfl fun n _ => by rw [(hL_Bdot n).2]
      rw [hs1, hs2] at hd0
      linarith
    -- Now assemble `dirDeriv4 (T_π · ![a, b]) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_Tπ : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (fun y => T_π y ![a, b]) x (L x)) := by
      have hchr_Tπ : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ m : Fin 4, ∑ τ : Fin 4,
            ((L x m * christoffel4 g x τ m a) * T_π x ![τ, b] +
             (L x m * christoffel4 g x τ m b) * T_π x ![a, τ])) :=
        IsSmoothLinCombOn.sum Finset.univ fun m _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            ((hT_π_mem τ b).smul_smooth ((hL_cd m).mul (hΓ_cd τ m a))).add
            ((hT_π_mem a τ).smul_smooth ((hL_cd m).mul (hΓ_cd τ m b)))
      have hBdot_terms : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x =>
            (-2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m a * ikBdot4 g L Z_ext ω_skew x ![m, b]) +
            (-2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m b * ikBdot4 g L Z_ext ω_skew x ![m, a])) :=
        ((IsSmoothLinCombOn.sum Finset.univ fun m _ =>
            (mem_ikZeroJet_Bdot g L Z_ext ω_skew m b).smul_smooth (hDL_cd m a)).smul_smooth
          contDiffOn_const).add
        ((IsSmoothLinCombOn.sum Finset.univ fun m _ =>
            (mem_ikZeroJet_Bdot g L Z_ext ω_skew m a).smul_smooth (hDL_cd m b)).smul_smooth
          contDiffOn_const)
      have hpal_terms : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ m : Fin 4, ∑ n : Fin 4, (L x m * L x n) *
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a))) :=
        IsSmoothLinCombOn.sum Finset.univ fun m _ =>
          IsSmoothLinCombOn.sum Finset.univ fun n _ =>
            ((((mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![m, a, b, n]).add
               (mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![m, b, a, n])).sub
              ((IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
                  (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ b).smul_smooth (hR4_cd τ n m a)).add
               (IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
                  (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ a).smul_smooth (hR4_cd τ n m b))))).smul_smooth
              ((hL_cd m).mul (hL_cd n))
      refine ((hBdot_terms.add hpal_terms).add hchr_Tπ).congr fun x hx => ?_
      -- Step A: `dirDeriv4 T_π = ∑_{m,n} L^m L^n (D_m D_n π)_{ab} + hchr_Tπ` via `hL_geod`
      have hgeod_slot : ∀ n : Fin 4, ∑ m : Fin 4, L x m * covDerivVecSlot4 g L x n m = 0 := by
        intro n
        have hg0 := congr_fun (hL_geod x hx) n
        simp only [Pi.zero_apply] at hg0
        unfold covDerivVec4 covDerivAlongVec4 at hg0
        unfold covDerivVecSlot4
        rw [← hg0]; simp only [Fin.sum_univ_four]; ring
      have hdir_eq_DDπ :
          dirDeriv4 (fun y => T_π y ![a, b]) x (L x) =
            (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
              covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b]) +
            (∑ m : Fin 4, ∑ τ : Fin 4,
              ((L x m * christoffel4 g x τ m a) * T_π x ![τ, b] +
               (L x m * christoffel4 g x τ m b) * T_π x ![a, τ])) := by
        unfold dirDeriv4
        have hdL : ∀ n : Fin 4, DifferentiableAt ℝ (fun y => L y n) x := fun n =>
          (((hL_cd n).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hdDπ : ∀ n : Fin 4, DifferentiableAt ℝ
            (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x := fun n =>
          (((hDπ_cd ![n, a, b]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        have hp_Tπ : ∀ m : Fin 4,
            pderiv4 m (fun y => T_π y ![a, b]) x =
              ∑ n : Fin 4,
                (pderiv4 m (fun y => L y n) x * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, b] +
                 L x n * pderiv4 m (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x) := by
          intro m; dsimp [T_π]
          rw [pderiv4_sum Finset.univ (fun n _ => (hdL n).fun_mul (hdDπ n)) m]
          exact Finset.sum_congr rfl fun n _ => pderiv4_mul (hdL n) (hdDπ n) m
        have hexp_DDπ : ∀ m n : Fin 4,
            covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
              pderiv4 m (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x -
                ∑ τ : Fin 4,
                  (christoffel4 g x τ m n * covDeriv04 g 2 (ikPi4 g Z_ext) x ![τ, a, b] +
                   christoffel4 g x τ m a * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, τ, b] +
                   christoffel4 g x τ m b * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, τ]) := by
          intro m n
          have hc4 : (![m, n, a, b] : Fin 4 → Fin 4) = Fin.cons m ![n, a, b] := by
            ext i; fin_cases i <;> rfl
          rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
          have h0 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 0 τ = ![τ, a, b] := by
            intro τ; ext i; fin_cases i <;> simp
          have h1 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 1 τ = ![n, τ, b] := by
            intro τ; ext i; fin_cases i <;> simp
          have h2 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 2 τ = ![n, a, τ] := by
            intro τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
          simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
        simp_rw [hp_Tπ, hexp_DDπ]
        have hg_mul : ∀ n : Fin 4,
            (∑ m : Fin 4, L x m * covDerivVecSlot4 g L x n m) *
              covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, b] = 0 :=
          fun n => by rw [hgeod_slot n, zero_mul]
        have hm0 := hg_mul 0
        have hm1 := hg_mul 1
        have hm2 := hg_mul 2
        have hm3 := hg_mul 3
        unfold covDerivVecSlot4 at hm0 hm1 hm2 hm3
        dsimp [T_π]
        simp only [Fin.sum_univ_four] at hm0 hm1 hm2 hm3 ⊢
        linear_combination hm0 + hm1 + hm2 + hm3
      -- Step B: Expand `(D_m D_n π)_{ab}` via `hDπ_eq_Γ` + `covDeriv_ikGamma4_comm`
      have hDDπ_pal : ∀ m n : Fin 4,
          covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b] +
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a] +
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a)) := by
        intro m n
        have hc4 : (![m, n, a, b] : Fin 4 → Fin 4) = Fin.cons m ![n, a, b] := by
          ext i; fin_cases i <;> rfl
        have hc_a : (![m, a, n, b] : Fin 4 → Fin 4) = Fin.cons m ![a, n, b] := by
          ext i; fin_cases i <;> rfl
        have hc_b : (![m, b, n, a] : Fin 4 → Fin 4) = Fin.cons m ![b, n, a] := by
          ext i; fin_cases i <;> rfl
        have hD_add :
            covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
              covDeriv04 g 3 (ikGamma4 g Z_ext) x ![m, a, n, b] +
              covDeriv04 g 3 (ikGamma4 g Z_ext) x ![m, b, n, a] := by
          rw [hc4, hc_a, hc_b, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons,
              Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          have hev : (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) =ᶠ[nhds x]
              (fun y => ikGamma4 g Z_ext y ![a, n, b] + ikGamma4 g Z_ext y ![b, n, a]) := by
            filter_upwards [hU_loc.mem_nhds hx] with y hy
            exact hDπ_eq_Γ y hy n a b
          have hd1 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![a, n, b]) x :=
            (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![b, n, a]) x :=
            (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
          rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_add hd1 hd2 m]
          have hu0 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 0 τ = ![τ, q, r] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          have hu1 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 1 τ = ![p, τ, r] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          have hu2 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 2 τ = ![p, q, τ] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
          simp_rw [hu0, hu1, hu2, hDπ_eq_Γ x hx]
          simp only [Fin.sum_univ_four]; ring
        have hp1 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx m a n b
        have hp2 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx m b n a
        linarith
      rw [hdir_eq_DDπ]
      simp_rw [hDDπ_pal]
      have ha_ll := hLL_DΓ x hx a b
      have hb_ll := hLL_DΓ x hx b a
      have hsplit_ll :
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            (covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b] +
             covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a] +
             ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
               lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
              (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
               ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a)))) =
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b]) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a]) +
          (∑ m : Fin 4, ∑ n : Fin 4, (L x m * L x n) *
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit_ll, ha_ll, hb_ll]
    -- Combine `dirDeriv4 Ḃ_{ab} = ½ dirDeriv4 T_π + ½ dirDeriv4 T_ω`
    refine (((hdir_Tπ.smul_smooth (contDiffOn_const (c := (1 / 2 : ℝ)))).add
      (hdir_Tω.smul_smooth (contDiffOn_const (c := (1 / 2 : ℝ)))))).congr fun x hx => ?_
    dsimp only [ikBaseTransField4]
    unfold dirDeriv4
    have hd1 : DifferentiableAt ℝ (fun y => T_π y ![a, b]) x :=
      (((hT_π_cd ![a, b]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ T_ω x :=
      ((hT_ω_cd.contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hev : (fun y => ikBdot4 g L Z_ext ω_skew y ![a, b]) =ᶠ[nhds x]
        (fun y => (1 / 2 : ℝ) * T_π y ![a, b] + (1 / 2 : ℝ) * T_ω y) := by
      filter_upwards [hU_loc.mem_nhds hx] with y hy
      exact hBdot_split y hy a b
    have hp : ∀ ρ : Fin 4,
        pderiv4 ρ (fun y => ikBdot4 g L Z_ext ω_skew y ![a, b]) x =
          (1 / 2 : ℝ) * pderiv4 ρ (fun y => T_π y ![a, b]) x +
          (1 / 2 : ℝ) * pderiv4 ρ T_ω x := by
      intro ρ
      rw [pderiv4_eq_of_eventuallyEq hev ρ,
          pderiv4_add (hd1.const_mul (1 / 2 : ℝ)) (hd2.const_mul (1 / 2 : ℝ)) ρ,
          pderiv4_const_mul hd1 (1 / 2 : ℝ) ρ, pderiv4_const_mul hd2 (1 / 2 : ℝ) ρ]
    simp_rw [hp]; simp only [Fin.sum_univ_four]; ring
  · -- Case 3 (`(2.13)`): `P_{abm}`
    let ω_T : Tensor04 2 := fun y idx => ω_skew y (idx 0) (idx 1)
    have hω_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_T y γ) U_loc :=
      fun γ => hω_cd (γ 0) (γ 1)
    have hDω_cd : ∀ γ : Fin 3 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 2 ω_T y γ) U_loc :=
      contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hω_T_cd
    -- Identity `P_{uvk} = Γ^{(Z)}_{kuv} - Γ^{(Z)}_{kvu} - (D_k ω_T)_{uv}` on `U_loc`
    have hP_eq_Γ : ∀ y ∈ U_loc, ∀ u v k : Fin 4,
        ikP4 g Z_ext ω_skew y ![u, v, k] =
          ikGamma4 g Z_ext y ![k, u, v] - ikGamma4 g Z_ext y ![k, v, u] -
          covDeriv04 g 2 ω_T y ![k, u, v] := by
      intro y hy u v k
      rw [hΓ_expand y hy k u v, hΓ_expand y hy k v u]
      have hs1 := hDπ_sym y hy k v u
      have hs2 := hDπ_sym y hy u k v
      have hs3 := hDπ_sym y hy v k u
      have hc : (![k, u, v] : Fin 3 → Fin 4) = Fin.cons k ![u, v] := by ext i; fin_cases i <;> rfl
      unfold ikP4
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [hc]; dsimp [ω_T]; linarith
    -- Differentiating `∑_r L^r P_{abr} = 0` in `m` gives `∑_r L^r (D_m P)_{abr} = - ∑_r (D_m L)^r P_{abr}`
    have hL_DmP : ∀ x ∈ U_loc,
        ∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] =
          -∑ r : Fin 4, covDerivVecSlot4 g L x r m * ikP4 g Z_ext ω_skew x ![a, b, r] := by
      intro x hx
      have hd0 : pderiv4 m (fun y => ∑ r : Fin 4, L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) x = 0 := by
        have hev : (fun y => ∑ r : Fin 4, L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) =ᶠ[nhds x]
            fun _ => 0 := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact h210_P y hy a b
        rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
      have hdL : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => L y r) x := fun r =>
        (((hL_cd r).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hdP : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x := fun r =>
        (((hP_cd ![a, b, r]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_sum Finset.univ (fun r _ => (hdL r).fun_mul (hdP r)) m] at hd0
      have hexp_p : (∑ r : Fin 4, pderiv4 m (fun y => L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) x) =
          ∑ r : Fin 4, (pderiv4 m (fun y => L y r) x * ikP4 g Z_ext ω_skew x ![a, b, r] +
            L x r * pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x) :=
        Finset.sum_congr rfl fun r _ => pderiv4_mul (hdL r) (hdP r) m
      rw [hexp_p] at hd0
      have hexp_DP : ∀ r : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] =
            pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r] +
                 christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r] +
                 christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        intro r
        have hc4 : (![m, a, b, r] : Fin 4 → Fin 4) = Fin.cons m ![a, b, r] := by
          ext i; fin_cases i <;> rfl
        rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
        have h0 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 0 τ = ![τ, b, r] := by
          intro τ; ext i; fin_cases i <;> simp
        have h1 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 1 τ = ![a, τ, r] := by
          intro τ; ext i; fin_cases i <;> simp
        have h2 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 2 τ = ![a, b, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
      simp_rw [hexp_DP]
      have hkill_a :
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ m a *
          (∑ r : Fin 4, L x r * ikP4 g Z_ext ω_skew x ![τ, b, r]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [h210_P x hx _ b, mul_zero, Finset.sum_const_zero]
      have hkill_b :
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ m b *
          (∑ r : Fin 4, L x r * ikP4 g Z_ext ω_skew x ![a, τ, r]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [h210_P x hx a _, mul_zero, Finset.sum_const_zero]
      have hsplit_p :
          (∑ r : Fin 4, L x r *
            (pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r] +
                 christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r] +
                 christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]))) =
          (∑ r : Fin 4, L x r * pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r]) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r]) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit_p, hkill_a, hkill_b, sub_zero, sub_zero]
      unfold covDerivVecSlot4
      simp only [Fin.sum_univ_four] at hd0 ⊢
      linarith
    -- Assemble all terms of `dirDeriv4 (P_{abm}) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hterm_P : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => -∑ r : Fin 4, covDerivVecSlot4 g L x r m * ikP4 g Z_ext ω_skew x ![a, b, r]) :=
      (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        (mem_ikZeroJet_P g L Z_ext ω_skew a b r).smul_smooth (hDL_cd r m)).neg
    have hterm_ωcomm : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => -∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * riemann4 g x τ a m r) * ω_skew x τ b +
           (L x r * riemann4 g x τ b m r) * ω_skew x a τ)) :=
      (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          ((mem_ikZeroJet_omega hg_loc L Z_ext hω_skew τ b).smul_smooth
            ((hL_cd r).mul (hR4_cd τ a m r))).add
          ((mem_ikZeroJet_omega hg_loc L Z_ext hω_skew a τ).smul_smooth
            ((hL_cd r).mul (hR4_cd τ b m r)))).neg
    have hterm_palP : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ r : Fin 4, L x r *
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a))) :=
      IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        (((mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![r, m, b, a]).sub
          (mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![r, m, a, b])).sub
         ((IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ b).smul_smooth (hR4_cd τ a r m)).sub
          (IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ a).smul_smooth (hR4_cd τ b r m)))).smul_smooth
          (hL_cd r)
    have hchr_P : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * christoffel4 g x τ r a) * ikP4 g Z_ext ω_skew x ![τ, b, m] +
           (L x r * christoffel4 g x τ r b) * ikP4 g Z_ext ω_skew x ![a, τ, m] +
           (L x r * christoffel4 g x τ r m) * ikP4 g Z_ext ω_skew x ![a, b, τ])) :=
      IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (((mem_ikZeroJet_P g L Z_ext ω_skew τ b m).smul_smooth ((hL_cd r).mul (hΓ_cd τ r a))).add
           ((mem_ikZeroJet_P g L Z_ext ω_skew a τ m).smul_smooth ((hL_cd r).mul (hΓ_cd τ r b)))).add
          ((mem_ikZeroJet_P g L Z_ext ω_skew a b τ).smul_smooth ((hL_cd r).mul (hΓ_cd τ r m)))
    refine (((hterm_P.add hterm_ωcomm).add hterm_palP).add hchr_P).congr fun x hx => ?_
    dsimp only [ikBaseTransField4]
    have hdir_eq_DP :
        dirDeriv4 (fun y => ikP4 g Z_ext ω_skew y ![a, b, m]) x (L x) =
          (∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m]) +
          (∑ r : Fin 4, ∑ τ : Fin 4,
            ((L x r * christoffel4 g x τ r a) * ikP4 g Z_ext ω_skew x ![τ, b, m] +
             (L x r * christoffel4 g x τ r b) * ikP4 g Z_ext ω_skew x ![a, τ, m] +
             (L x r * christoffel4 g x τ r m) * ikP4 g Z_ext ω_skew x ![a, b, τ])) := by
      unfold dirDeriv4
      have hexp : ∀ r : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m] =
            pderiv4 r (fun y => ikP4 g Z_ext ω_skew y ![a, b, m]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ r a * ikP4 g Z_ext ω_skew x ![τ, b, m] +
                 christoffel4 g x τ r b * ikP4 g Z_ext ω_skew x ![a, τ, m] +
                 christoffel4 g x τ r m * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        intro r
        have hc4 : (![r, a, b, m] : Fin 4 → Fin 4) = Fin.cons r ![a, b, m] := by
          ext i; fin_cases i <;> rfl
        rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
        have h0 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 0 τ = ![τ, b, m] := by
          intro τ; ext i; fin_cases i <;> simp
        have h1 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 1 τ = ![a, τ, m] := by
          intro τ; ext i; fin_cases i <;> simp
        have h2 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 2 τ = ![a, b, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
      simp_rw [hexp]; simp only [Fin.sum_univ_four]; ring
    have hDP_pal : ∀ r : Fin 4,
        covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m] =
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] -
          (∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ)) +
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a)) := by
      intro r
      have hD_decomp : ∀ w k : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![w, a, b, k] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![w, k, a, b] -
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![w, k, b, a] -
            covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![w, k, a, b] := by
        intro w k
        have hc0 : (![w, a, b, k] : Fin 4 → Fin 4) = Fin.cons w ![a, b, k] := by
          ext i; fin_cases i <;> rfl
        have hc1 : (![w, k, a, b] : Fin 4 → Fin 4) = Fin.cons w ![k, a, b] := by
          ext i; fin_cases i <;> rfl
        have hc2 : (![w, k, b, a] : Fin 4 → Fin 4) = Fin.cons w ![k, b, a] := by
          ext i; fin_cases i <;> rfl
        rw [hc0, hc1, hc2, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons,
            Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        have hev : (fun y => ikP4 g Z_ext ω_skew y ![a, b, k]) =ᶠ[nhds x]
            (fun y => ikGamma4 g Z_ext y ![k, a, b] - ikGamma4 g Z_ext y ![k, b, a] -
              covDeriv04 g 2 ω_T y ![k, a, b]) := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact hP_eq_Γ y hy a b k
        have hd1 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![k, a, b]) x :=
          (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![k, b, a]) x :=
          (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd3 : DifferentiableAt ℝ (fun y => covDeriv04 g 2 ω_T y ![k, a, b]) x :=
          (((hDω_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_sub (hd1.fun_sub hd2) hd3 w, pderiv4_sub hd1 hd2 w]
        have hu0 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 0 τ = ![τ, q, s] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 1 τ = ![p, τ, s] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        have hu2 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 2 τ = ![p, q, τ] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [hu0, hu1, hu2, hP_eq_Γ x hx]
        simp only [Fin.sum_univ_four]; ring
      have hω_comm :
          covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![m, r, a, b] -
            covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![r, m, a, b] =
          -∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ) := by
        have hr := covDeriv04_comm hg_loc (fun γ => (hω_T_cd γ).of_le (by simp)) hx m r ![a, b]
        have hc1 : Fin.cons m (Fin.cons r ![a, b]) = ![m, r, a, b] := by ext i; fin_cases i <;> rfl
        have hc2 : Fin.cons r (Fin.cons m ![a, b]) = ![r, m, a, b] := by ext i; fin_cases i <;> rfl
        rw [hc1, hc2, Fin.sum_univ_two] at hr
        have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1] at hr
        simp_rw [hu0, hu1, ← Finset.sum_add_distrib] at hr
        exact hr
      have hd_rm := hD_decomp r m
      have hd_mr := hD_decomp m r
      have hp1 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx r m a b
      have hp2 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx r m b a
      linarith
    rw [hdir_eq_DP]
    simp_rw [hDP_pal]
    have hm_sum := hL_DmP x hx
    have hsplit_r :
        (∑ r : Fin 4, L x r *
          (covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] -
           (∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ)) +
           ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
             lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
            (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
             ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a)))) =
        (∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r]) +
        (-∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * riemann4 g x τ a m r) * ω_skew x τ b +
           (L x r * riemann4 g x τ b m r) * ω_skew x a τ)) +
        (∑ r : Fin 4, L x r *
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_r, hm_sum]

/-- **Section 2B Main Theorem (Ionescu–Klainerman 2013, Proposition 2.9 & eq. `(2.25)`,
Alexakis–Ionescu–Klainerman 2010, eq. `(5.13)`)**:
given a smooth stationary 4D Einstein-vacuum spacetime `(stationaryCylinder4 W_amb, g, T = ∂₀)`,
a `T`-invariant smooth boundary defining function `f` with `∇f(0, q₀) ≠ 0`, and a smooth
Killing vector field `Z_neg` on `stationaryCylinder4 W_neg` (`{f < f(0, q₀)} ⊆ W_neg`) commuting
with `T`, there exist an open neighborhood `W_loc ⊆ V_f` of `q₀`, a smooth `T`-invariant
transverse geodesic field `L` with `L(f)(0, q₀) > 0`, a smooth `T`-invariant candidate extension
`Z_ext` agreeing with `Z_neg` on `{f < f(0, q₀)}`, and finite smooth `T`-invariant scalar families
`G : ikWaveIdx4 → Vec4 → ℝ` (`256` components) and `H : ikTransIdx4 → Vec4 → ℝ` (`480` components)
vanishing on `{f < f(0, q₀)}` such that:
1. on every compact subset `K ⊆ stationaryCylinder4 W_loc`, `(G, H)` satisfies the closed
   wave-transport differential inequality system `(2.25)` with no derivatives of `H` on the RHS; and
2. vanishing of `H` at any point `x ∈ stationaryCylinder4 W_loc` implies `(ℒ_{Z_ext} g)(x) = 0`. -/
theorem exists_closed_wave_transport_killing_system
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_neg, lieBracket4 stationaryVec4 Z_neg x = 0) :
    ∃ (W_loc : Set Vec3) (L Z_ext : VecField4)
      (G : ikWaveIdx4 → Vec4 → ℝ) (H : ikTransIdx4 → Vec4 → ℝ),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ V_f ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L (spacetimePoint4 0 q₀)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x) ∧
      (∀ i : ikWaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (G i) (stationaryCylinder4 W_loc)) ∧
      (∀ j : ikTransIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (H j) (stationaryCylinder4 W_loc)) ∧
      (∀ i : ikWaveIdx4, ∀ q ∈ W_loc, ∀ t : ℝ,
        G i (spacetimePoint4 t q) = G i (spacetimePoint4 0 q)) ∧
      (∀ j : ikTransIdx4, ∀ q ∈ W_loc, ∀ t : ℝ,
        H j (spacetimePoint4 t q) = H j (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) →
        (∀ i : ikWaveIdx4, G i x = 0) ∧ (∀ j : ikTransIdx4, H j x = 0)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc,
        (∀ j : ikTransIdx4, H j x = 0) → ∀ a b : Fin 4, lieDerivMetric4 Z_ext g x a b = 0) ∧
      (∀ K : Set Vec4, IsCompact K → K ⊆ stationaryCylinder4 W_loc →
        ∃ M : ℝ, 0 ≤ M ∧
          (∀ x ∈ K, ∀ i : ikWaveIdx4,
            |waveOp4 g (G i) x| ≤
              M * ((∑ l : ikWaveIdx4, |G l x|) +
                   (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                   (∑ m : ikTransIdx4, |H m x|))) ∧
          (∀ x ∈ K, ∀ j : ikTransIdx4,
            |dirDeriv4 (H j) x (L x)| ≤
              M * ((∑ l : ikWaveIdx4, |G l x|) +
                   (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                   (∑ m : ikTransIdx4, |H m x|)))) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  obtain ⟨W_loc, L, Z_ext, ω_skew, hW_loc, hq₀_loc, hW_loc_sub,
      hL_cd, hZ_cd, hω_cd, hL_time, hZ_time, hω_time, hL_geod,
      hZ_agree, hω_agree, hω_skew, hZ_jacobi, hω_transport, htransport_zero, hLf_pos⟩ :=
    exists_transverse_geodesic_killing_extension_candidates hW_amb hV_f hW_neg
      hV_f_sub hW_neg_sub hg hT_kill hq₀ hf_cd hf_stat hf_grad hsub_neg hZ_kill hZ_comm
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hg_vac_loc : SatisfiesEinsteinVacuum4 g U_loc :=
    ⟨hg_loc, fun x hx => hg_vac.ricci_zero x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  let G : ikWaveIdx4 → Vec4 → ℝ := ikWaveField4 g Z_ext ω_skew
  let H : ikTransIdx4 → Vec4 → ℝ := ikTransField4 g L Z_ext ω_skew
  -- Smoothness of `(G, H)` and `0`-jets `(W, B, Ḃ, P)`
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z_ext g y p q) U_loc := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul (contDiffOn_pderiv4_top p hU_loc (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul (contDiffOn_pderiv4_top q hU_loc (hZ_cd ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z_ext ω_skew y γ) U_loc :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω_cd (γ 0) (γ 1)))
  have hBdot_cd : ∀ γ : Fin 2 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikBdot4 g L Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikBdot4
    have hDB := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hB_cd
    exact ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (hDB _)
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hω_cd (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikW4 boxProdR4
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc a b c d
    have hR_cd : ∀ δ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y δ) U_loc :=
      fun δ => hRl (δ 0) (δ 1) (δ 2) (δ 3)
    have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU_loc hg_loc.smooth hdet_loc p q
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z_ext 4 (riemannTensor04 g) y γ) U_loc := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ_cd σ).mul (contDiffOn_pderiv4_top σ hU_loc (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU_loc (hZ_cd ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    exact ((((hB_cd _).mul (hRl _ _ _ _)).add ((hB_cd _).mul (hRl _ _ _ _))).add
           ((hB_cd _).mul (hRl _ _ _ _))).add ((hB_cd _).mul (hRl _ _ _ _))
  have hG_cd : ∀ i : ikWaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U_loc :=
    fun i => hW_cd ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have hbase_cd : ∀ b : ikBaseTransIdx4,
      ContDiffOn ℝ (⊤ : ℕ∞) (ikBaseTransField4 g L Z_ext ω_skew b) U_loc := by
    intro b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_cd ![u, v]
    · exact hBdot_cd ![u, v]
    · exact hP_cd ![u, v, w]
  have hH_cd : ∀ j : ikTransIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (H j) U_loc := by
    intro ⟨b, o⟩; cases o with
    | none => exact hbase_cd b
    | some μ => exact contDiffOn_pderiv4_top μ hU_loc (hbase_cd b)
  have hzeroJet_diff : ∀ m : ikZeroJetIdx4,
      DifferentiableOn ℝ (ikZeroJetField4 g L Z_ext ω_skew m) U_loc := by
    intro m; cases m with
    | inl i => exact (hG_cd i).differentiableOn (by simp)
    | inr b => exact (hbase_cd b).differentiableOn (by simp)
  -- Time-independence of `(G, H)`
  obtain ⟨hg_time, hginv_time, _, hriem_time⟩ :=
    stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hπ_time : ∀ p q : Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      lieDerivMetric4 Z_ext g (spacetimePoint4 t q') p q =
        lieDerivMetric4 Z_ext g (spacetimePoint4 0 q') p q := by
    intro p q q' hq' t
    unfold lieDerivMetric4
    have hg_entry : ∀ u v : Fin 4, ∀ q'' ∈ W_loc, ∀ τ : ℝ,
        g (spacetimePoint4 τ q'') u v = g (spacetimePoint4 0 q'') u v :=
      fun u v q'' hq'' τ => congr_fun (congr_fun (hg_time q'' (hW_loc_amb hq'') τ) u) v
    have hdg : ∀ ρ : Fin 4,
        pderiv4 ρ (fun y => g y p q) (spacetimePoint4 t q') =
          pderiv4 ρ (fun y => g y p q) (spacetimePoint4 0 q') :=
      fun ρ => time_indep_pderiv4 hW_loc ((hg_loc.smooth p q).of_le (by simp))
        (hg_entry p q) ρ q' hq' t
    have hdZ : ∀ u ρ : Fin 4,
        pderiv4 u (fun y => Z_ext y ρ) (spacetimePoint4 t q') =
          pderiv4 u (fun y => Z_ext y ρ) (spacetimePoint4 0 q') :=
      fun u ρ => time_indep_pderiv4 hW_loc ((hZ_cd ρ).of_le (by simp))
        (fun q'' hq'' τ => congr_fun (hZ_time q'' hq'' τ) ρ) u q' hq' t
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun ρ _ => by rw [congr_fun (hZ_time q' hq' t) ρ, hdg ρ])
      (Finset.sum_congr rfl fun ρ _ => by rw [hg_entry ρ q q' hq' t, hdZ p ρ]))
      (Finset.sum_congr rfl fun ρ _ => by rw [hg_entry p ρ q' hq' t, hdZ q ρ])
  have hB_time : ∀ γ : Fin 2 → Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikB4 g Z_ext ω_skew (spacetimePoint4 t q') γ =
        ikB4 g Z_ext ω_skew (spacetimePoint4 0 q') γ := by
    intro γ q' hq' t; unfold ikB4
    rw [hπ_time (γ 0) (γ 1) q' hq' t, hω_time q' hq' t (γ 0) (γ 1)]
  have hBdot_time : ∀ γ : Fin 2 → Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikBdot4 g L Z_ext ω_skew (spacetimePoint4 t q') γ =
        ikBdot4 g L Z_ext ω_skew (spacetimePoint4 0 q') γ := by
    intro γ q' hq' t; unfold ikBdot4
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [congr_fun (hL_time q' hq' t) ρ,
        covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
          (fun δ => (hB_cd δ).of_le (by simp)) hB_time _ q' hq' t]
  have hP_time : ∀ γ : Fin 3 → Fin 4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikP4 g Z_ext ω_skew (spacetimePoint4 t q') γ =
        ikP4 g Z_ext ω_skew (spacetimePoint4 0 q') γ := by
    intro γ q' hq' t; unfold ikP4
    have hDπ_t := covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
      (k := 2) (V := ikPi4 g Z_ext) (fun δ => (hπ_cd (δ 0) (δ 1)).of_le (by simp))
      (fun δ => hπ_time (δ 0) (δ 1))
    have hDω_t := covDeriv04_time_indep hW_amb hW_loc hW_loc_amb hg hT_kill
      (k := 2) (V := fun y i => ω_skew y (i 0) (i 1))
      (fun δ => (hω_cd (δ 0) (δ 1)).of_le (by simp))
      (fun δ q'' hq'' τ => hω_time q'' hq'' τ (δ 0) (δ 1))
    exact congr_arg₂ (· - ·) (congr_arg₂ (· - ·)
      (hDπ_t _ q' hq' t) (hDπ_t _ q' hq' t)) (hDω_t _ q' hq' t)
  have hG_time : ∀ i : ikWaveIdx4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      G i (spacetimePoint4 t q') = G i (spacetimePoint4 0 q') := by
    intro i q' hq' t; dsimp [G, ikWaveField4]; unfold ikW4 boxProdR4
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc a b c d
    have hR_t : ∀ δ : Fin 4 → Fin 4, ∀ q'' ∈ W_loc, ∀ τ : ℝ,
        riemannTensor04 g (spacetimePoint4 τ q'') δ =
          riemannTensor04 g (spacetimePoint4 0 q'') δ :=
      fun δ q'' hq'' τ => hriem_time q'' (hW_loc_amb hq'') τ (δ 0) (δ 1) (δ 2) (δ 3)
    have hLR_t := lieDeriv04_time_indep hW_loc (fun μ => (hZ_cd μ).of_le (by simp)) hZ_time
      (V := riemannTensor04 g) (fun δ => (hRl (δ 0) (δ 1) (δ 2) (δ 3)).of_le (by simp)) hR_t
      ![i.1, i.2.1, i.2.2.1, i.2.2.2] q' hq' t
    refine congr_arg₂ (· - ·) hLR_t
      (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
    have hgi_eq : (g (spacetimePoint4 t q'))⁻¹ σ τ = (g (spacetimePoint4 0 q'))⁻¹ σ τ :=
      congr_fun (congr_fun (hginv_time q' (hW_loc_amb hq') t) σ) τ
    refine congr_arg₂ (· * ·) hgi_eq ?_
    simp_rw [hB_time _ q' hq' t, hriem_time q' (hW_loc_amb hq') t]
  have hbase_time : ∀ b : ikBaseTransIdx4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      ikBaseTransField4 g L Z_ext ω_skew b (spacetimePoint4 t q') =
        ikBaseTransField4 g L Z_ext ω_skew b (spacetimePoint4 0 q') := by
    intro b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_time ![u, v]
    · exact hBdot_time ![u, v]
    · exact hP_time ![u, v, w]
  have hH_time : ∀ j : ikTransIdx4, ∀ q' ∈ W_loc, ∀ t : ℝ,
      H j (spacetimePoint4 t q') = H j (spacetimePoint4 0 q') := by
    intro ⟨b, o⟩ q' hq' t; cases o with
    | none => exact hbase_time b q' hq' t
    | some μ =>
      exact time_indep_pderiv4 hW_loc ((hbase_cd b).of_le (by simp)) (hbase_time b) μ q' hq' t
  -- Vanishing of `(G, H)` on the open sublevel region `U_sub = {x ∈ U_loc | f x < f(0, q₀)}`
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hU_Vf : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  let U_sub : Set Vec4 := {x ∈ U_loc | f x < f p₀}
  have hU_sub_open : IsOpen U_sub := by
    have hf_cont_loc : ContinuousOn f U_loc :=
      hf_cd.continuousOn.mono (stationaryCylinder4_mono hW_loc_sub)
    exact hf_cont_loc.isOpen_inter_preimage hU_loc isOpen_Iio
  have hU_sub_in_neg : U_sub ⊆ stationaryCylinder4 W_neg := by
    intro y ⟨hy_loc, hfy⟩
    let q_y : Vec3 := fun i : Fin 3 => y i.succ
    have hy_pt : spacetimePoint4 (y 0) q_y = y := by
      ext m; refine Fin.cases ?_ ?_ m <;> simp [spacetimePoint4, q_y]
    have hqy_Vf : q_y ∈ V_f := hW_loc_sub hy_loc
    have hf0 : f (spacetimePoint4 0 q_y) < f p₀ := by
      have ht := hf_time q_y hqy_Vf (y 0)
      rw [hy_pt] at ht; linarith
    exact hsub_neg q_y hqy_Vf hf0
  have hπ_zero_sub : ∀ y ∈ U_sub, ∀ a b : Fin 4, lieDerivMetric4 Z_ext g y a b = 0 := by
    intro y hy a b
    unfold lieDerivMetric4
    have hevZ : ∀ ρ : Fin 4, (fun z => Z_ext z ρ) =ᶠ[nhds y] (fun z => Z_neg z ρ) := by
      intro ρ
      filter_upwards [hU_sub_open.mem_nhds hy] with z hz
      exact congr_fun (hZ_agree z hz.1 hz.2) ρ
    have hz_eq := hZ_agree y hy.1 hy.2
    simp_rw [pderiv4_eq_of_eventuallyEq (hevZ _) _, hz_eq]
    exact hZ_kill.killing y (hU_sub_in_neg hy) a b
  have hZ_ext_kill_sub : IsKillingField4 Z_ext g U_sub :=
    ⟨fun μ => (hZ_cd μ).mono (fun _ h => h.1), hπ_zero_sub⟩
  have hg_sub : IsSmoothLorentzianMetric4 g U_sub :=
    ⟨hU_sub_open, fun μ ν => (hg_loc.smooth μ ν).mono (fun _ h => h.1),
     fun y hy => hg_loc.lorentzian y hy.1⟩
  have hB_zero_sub : ∀ y ∈ U_sub, ∀ γ : Fin 2 → Fin 4, ikB4 g Z_ext ω_skew y γ = 0 := by
    intro y hy γ; unfold ikB4
    rw [hπ_zero_sub y hy (γ 0) (γ 1), hω_agree y hy.1 hy.2 (γ 0) (γ 1)]; ring
  have hG_zero_sub : ∀ y ∈ U_sub, ∀ i : ikWaveIdx4, G i y = 0 := by
    intro y hy i; dsimp [G, ikWaveField4]; unfold ikW4 boxProdR4
    have hLR0 := lieDeriv04_riemannLow4_eq_zero_of_killing hg_sub hZ_ext_kill_sub hy
      i.1 i.2.1 i.2.2.1 i.2.2.2
    rw [hLR0]
    simp_rw [hB_zero_sub y hy, zero_mul, add_zero, mul_zero, Finset.sum_const_zero, sub_self]
  have hbase_zero_sub : ∀ y ∈ U_sub, ∀ b : ikBaseTransIdx4,
      ikBaseTransField4 g L Z_ext ω_skew b y = 0 := by
    intro y hy b
    have hDB0 : ∀ u p q : Fin 4,
        covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons u ![p, q]) = 0 := by
      intro u p q; rw [covDeriv04_cons]
      have hev : (fun z => ikB4 g Z_ext ω_skew z ![p, q]) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hB_zero_sub z hz ![p, q]
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      simp_rw [hB_zero_sub y hy, mul_zero, Finset.sum_const_zero, sub_self]
    have hDπ0 : ∀ u p q : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![p, q]) = 0 := by
      intro u p q; rw [covDeriv04_cons]
      have hev : (fun z => ikPi4 g Z_ext z ![p, q]) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hπ_zero_sub z hz p q
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      simp_rw [ikPi4, hπ_zero_sub y hy, mul_zero, Finset.sum_const_zero, sub_self]
    have hDω0 : ∀ u p q : Fin 4,
        covDeriv04 g 2 (fun z i => ω_skew z (i 0) (i 1)) y (Fin.cons u ![p, q]) = 0 := by
      intro u p q; rw [covDeriv04_cons]
      have hfn : (fun z => ω_skew z (![p, q] 0) (![p, q] 1)) = (fun z => ω_skew z p q) := rfl
      have hev : (fun z => ω_skew z p q) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hω_agree z hz.1 hz.2 p q
      rw [hfn, pderiv4_eq_of_eventuallyEq hev u, pderiv4_const, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun τ _ => by
        rw [hω_agree y hy.1 hy.2, mul_zero]
    rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_zero_sub y hy ![u, v]
    · dsimp [ikBaseTransField4]; unfold ikBdot4
      simp_rw [hDB0, mul_zero, Finset.sum_const_zero]
    · dsimp [ikBaseTransField4]; unfold ikP4
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [hDπ0, hDπ0, hDω0]; ring
  have hH_zero_sub : ∀ y ∈ U_sub, ∀ j : ikTransIdx4, H j y = 0 := by
    intro y hy ⟨b, o⟩; cases o with
    | none => exact hbase_zero_sub y hy b
    | some μ =>
      dsimp [H, ikTransField4]
      have hev : ikBaseTransField4 g L Z_ext ω_skew b =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hU_sub_open.mem_nhds hy] with z hz
        exact hbase_zero_sub z hz b
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]
  -- Recovery of `ℒ_{Z_ext} g = 0` from `H = 0`
  have hkill_of_H : ∀ x ∈ U_loc, (∀ j : ikTransIdx4, H j x = 0) →
      ∀ a b : Fin 4, lieDerivMetric4 Z_ext g x a b = 0 := by
    intro x hx hH0 a b
    have h1 : ikB4 g Z_ext ω_skew x ![a, b] = 0 := hH0 (Sum.inl (a, b), none)
    have h2 : ikB4 g Z_ext ω_skew x ![b, a] = 0 := hH0 (Sum.inl (b, a), none)
    rw [(ikPi4_and_omega_from_ikB4 hg_loc hω_skew hx a b).1, h1, h2, add_zero]
  -- `IsSmoothLinCombOn U_loc (ikFullJetField4 ...)` for all `□_g (G i)` and `dirDeriv4 (H j) · (L ·)`
  have hwave_lin : ∀ i : ikWaveIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
        (fun x => waveOp4 g (G i) x) :=
    fun i => ik_lemma_2_8_wave_W hg_vac_loc L Z_ext hZ_cd hω_cd hω_skew ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have htrans0_lin : ∀ b : ikBaseTransIdx4,
      IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b) x (L x)) :=
    ik_lemma_2_7_transport hW_amb hV_f hW_loc hV_f_sub hW_loc_sub
      hg hT_kill hf_cd hf_stat hsub_neg hZ_kill hL_cd hZ_cd hω_cd hL_time hZ_time hω_time
      hL_geod hZ_agree hω_agree hω_skew hZ_jacobi hω_transport htransport_zero
  have htrans_lin : ∀ j : ikTransIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (H j) x (L x)) := by
    intro ⟨b, o⟩; cases o with
    | none => exact mem_ikFullJet_of_mem_ikZeroJet (htrans0_lin b)
    | some γ =>
      dsimp only [H, ikTransField4]
      have hjet1 := IsSmoothLinCombOn.pderiv4_jet hU_loc hzeroJet_diff (htrans0_lin b) γ
      have hjet1_full : IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
          (pderiv4 γ (fun y => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b) y (L y))) := by
        refine IsSmoothLinCombOn.map_basis (fun p => ?_) hjet1
        rcases p with ⟨m, om⟩
        cases m with
        | inl i =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inl (i, none))
          | some μ => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inl (i, some μ))
        | inr b' =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inr (b', none))
          | some μ => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew) (Sum.inr (b', some μ))
      have hcomm_term : IsSmoothLinCombOn U_loc (ikFullJetField4 g L Z_ext ω_skew)
          (fun x => ∑ ρ : Fin 4,
            pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ (ikBaseTransField4 g L Z_ext ω_skew b) x) :=
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          (IsSmoothLinCombOn.basis (ikFullJetField4 g L Z_ext ω_skew)
            (Sum.inr (b, some ρ))).smul_smooth (contDiffOn_pderiv4_top γ hU_loc (hL_cd ρ))
      refine (hjet1_full.sub hcomm_term).congr fun x hx => ?_
      exact dirDeriv4_pderiv4_comm_vecField hU_loc hL_cd ((hbase_cd b).of_le (by simp)) hx γ
  -- Identify `∑ m : ikFullJetIdx4, |ikFullJetField4 m x|` with `∑ |G| + ∑ |∂G| + ∑ |H|`
  have hjet_norm_eq : ∀ x : Vec4,
      (∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x|) =
        (∑ l : ikWaveIdx4, |G l x|) +
        (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
        (∑ m : ikTransIdx4, |H m x|) := by
    intro x
    have h1 : (∑ p : ikWaveIdx4 × Option (Fin 4),
        |ikFullJetField4 g L Z_ext ω_skew (Sum.inl p) x|) =
        (∑ l : ikWaveIdx4, |G l x|) +
        (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) := by
      rw [Fintype.sum_prod_type]
      have hopt : ∀ l : ikWaveIdx4,
          (∑ o : Option (Fin 4), |ikFullJetField4 g L Z_ext ω_skew (Sum.inl (l, o)) x|) =
            |G l x| + ∑ μ : Fin 4, |pderiv4 μ (G l) x| :=
        fun l => Fintype.sum_option _
      simp_rw [hopt, Finset.sum_add_distrib]
    have h2 : (∑ p : ikTransIdx4,
        |ikFullJetField4 g L Z_ext ω_skew (Sum.inr p) x|) =
        ∑ m : ikTransIdx4, |H m x| :=
      Finset.sum_congr rfl fun _ _ => rfl
    exact (Fintype.sum_sum_type _).trans (congr_arg₂ (· + ·) h1 h2)
  -- Package all assertions including the uniform compact-subset `(2.25)` differential inequality
  refine ⟨W_loc, L, Z_ext, G, H, hW_loc, hq₀_loc, hW_loc_sub,
    hL_cd, hZ_cd, hL_time, hZ_time, hLf_pos, hZ_agree,
    hG_cd, hH_cd, hG_time, hH_time,
    fun x hx hfx => ⟨hG_zero_sub x ⟨hx, hfx⟩, hH_zero_sub x ⟨hx, hfx⟩⟩,
    hkill_of_H, ?_⟩
  intro K hK hKU
  have hC_G : ∀ i : ikWaveIdx4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, |waveOp4 g (G i) x| ≤
        C * ∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x| :=
    fun i => (hwave_lin i).abs_le_on_compact hK hKU
  have hC_H : ∀ j : ikTransIdx4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, |dirDeriv4 (H j) x (L x)| ≤
        C * ∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x| :=
    fun j => (htrans_lin j).abs_le_on_compact hK hKU
  choose CG hCG_nn hCG_le using hC_G
  choose CH hCH_nn hCH_le using hC_H
  let M_G : ℝ := ∑ i : ikWaveIdx4, CG i
  let M_H : ℝ := ∑ b : ikBaseTransIdx4, ∑ o : Option (Fin 4), CH (b, o)
  have hMG_nn : 0 ≤ M_G := Finset.sum_nonneg fun i _ => hCG_nn i
  have hMH_nn : 0 ≤ M_H := Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun o _ => hCH_nn (b, o)
  have hJ_nn : ∀ x : Vec4, 0 ≤ ∑ m : ikFullJetIdx4, |ikFullJetField4 g L Z_ext ω_skew m x| :=
    fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M_G + M_H, add_nonneg hMG_nn hMH_nn, ?_, ?_⟩
  · intro x hx i
    rw [← hjet_norm_eq x]
    have h1 : CG i ≤ M_G :=
      Finset.single_le_sum (fun l _ => hCG_nn l) (Finset.mem_univ i)
    have hi_le : CG i ≤ M_G + M_H := le_add_of_le_of_nonneg h1 hMH_nn
    exact (hCG_le i x hx).trans (mul_le_mul_of_nonneg_right hi_le (hJ_nn x))
  · intro x hx j
    rw [← hjet_norm_eq x]
    have ho : CH (j.1, j.2) ≤ ∑ o : Option (Fin 4), CH (j.1, o) :=
      Finset.single_le_sum (fun o _ => hCH_nn (j.1, o)) (Finset.mem_univ j.2)
    have hb : (∑ o : Option (Fin 4), CH (j.1, o)) ≤ M_H :=
      Finset.single_le_sum
        (fun b _ => Finset.sum_nonneg fun o _ => hCH_nn (b, o))
        (Finset.mem_univ j.1)
    have hj_le : CH j ≤ M_G + M_H := le_add_of_nonneg_of_le hMG_nn (ho.trans hb)
    exact (hCH_le j x hx).trans (mul_le_mul_of_nonneg_right hj_le (hJ_nn x))

end TruthMines.DegenerateErgoregionKillingExtension
