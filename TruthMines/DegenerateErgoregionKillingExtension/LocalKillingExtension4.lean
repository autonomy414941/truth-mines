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

end TruthMines.DegenerateErgoregionKillingExtension
