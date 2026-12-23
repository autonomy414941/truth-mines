module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarMetric

/-!
# Step 1A Foundation: `C^∞` Parametric ODE Flows, Pole-Free `SO(2)` Cohomology, Sphere Zeros, and 1D Near-Horizon Einstein ODE Classification

Provides four `0 sorry` analytical pillars for constructing the calibrated two-sided stationary
Gaussian null collar (`StationaryGaussianNullCollar4`) from `RotatingMeanDegenerateHorizonData4`:

1. **Banach-IFT `C^∞` Parametric ODE Flow Theorem (`exists_contDiffOn_ode_flow_on_compact`)**:
   proves existence, uniqueness, local flow group law, and joint `ContDiffOn ℝ (⊤ : ℕ∞)` smoothness
   of `(t, x) ↦ Φ t x` for any `C^∞` vector field on an open subset of an inner-product space
   around any compact initial set `K`.
2. **Pole-Free `C^∞(O_S2)` `SO(2)` Cohomological Integral Operator (`solveRotZCohomology3`)**:
   globally smooth `(θ - π)` integral solver for `(d/dα)|_{α=0} G(rotZ3 α q) = F(q)` across both
   poles of `unitSphere2`.
3. **Calculus Hairy Ball Theorem on `unitSphere2` (`exists_zero_of_smooth_tangent_field_on_unitSphere2`)**:
   Milnor's 3D spherical-shell Jacobian polynomial proof that every `C¹` tangent vector field on
   `unitSphere2` vanishes at some pole `p₀ ∈ unitSphere2`.
4. **1D Pure-Vacuum Near-Horizon ODE Classification (`near_horizon_axisymmetric_vacuum_ode_unique`)**:
   solves the axisymmetric 4D pure-vacuum degenerate horizon Ricci equations on `[-1, 1]` to obtain
   the exact extremal Kerr / NHEK horizon profiles `Γ_DL(y) = a₀²(1 + y²)` and
   `P(y) = 2(1 - y²)/(1 + y²)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff NNReal Pointwise Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Part 1: Banach Inverse Function Theorem & `C^∞` Parametric ODE Flows (`0 sorry`) -/

/-- Closed unit parameter interval `[-1, 1]` for rescaled ODE trajectories. -/
abbrev OdeUnitIcc : Type := Icc (-1 : ℝ) 1

instance : Nonempty OdeUnitIcc := ⟨⟨0, by norm_num, by norm_num⟩⟩

/-- Continuous clamping `ℝ → Icc (-1, 1)`. -/
def clampOdeUnitIcc (τ : ℝ) : OdeUnitIcc :=
  ⟨max (-1) (min 1 τ), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clampOdeUnitIcc : Continuous clampOdeUnitIcc :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampOdeUnitIcc_eq_of_mem {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    clampOdeUnitIcc τ = ⟨τ, hτ⟩ := by
  ext
  change max (-1) (min 1 τ) = τ
  rw [min_eq_right hτ.2, max_eq_right hτ.1]

@[simp] lemma clampOdeUnitIcc_coe (s : OdeUnitIcc) : clampOdeUnitIcc (s : ℝ) = s :=
  clampOdeUnitIcc_eq_of_mem s.2

/-- Sup-norm Banach space of continuous paths `Icc (-1, 1) →ᵇ E`. -/
abbrev OdePath (E : Type*) [PseudoMetricSpace E] : Type _ :=
  BoundedContinuousFunction OdeUnitIcc E

/-- Construct an `OdePath E` from a continuous map on compact `OdeUnitIcc`. -/
def mkOdePath {E : Type*} [PseudoMetricSpace E] (f : OdeUnitIcc → E) (hf : Continuous f) :
    OdePath E :=
  BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩

@[simp] lemma mkOdePath_apply {E : Type*} [PseudoMetricSpace E]
    (f : OdeUnitIcc → E) (hf : Continuous f) (s : OdeUnitIcc) :
    mkOdePath f hf s = f s := rfl

/-- Constant-path continuous linear embedding `E →L[ℝ] OdePath E`. -/
def constOdePathCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] OdePath E :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.const OdeUnitIcc x
      map_add' := fun x y => by ext s; rfl
      map_smul' := fun c x => by ext s; rfl }
    1
    (fun x => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun _ => le_rfl)

@[simp] lemma constOdePathCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (s : OdeUnitIcc) :
    constOdePathCLM E x s = x := rfl

/-- Bounded linear Volterra integration operator `(V η)(s) = ∫ τ in 0..s, η(clamp τ)` on
`OdePath E`. -/
def volterraOdeCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    OdePath E →L[ℝ] OdePath E :=
  LinearMap.mkContinuous
    { toFun := fun η =>
        mkOdePath (fun s => ∫ τ in (0 : ℝ)..(s : ℝ), η (clampOdeUnitIcc τ))
          ((intervalIntegral.continuous_primitive
            (fun a b => (η.continuous.comp continuous_clampOdeUnitIcc).intervalIntegrable a b) 0).comp
            continuous_subtype_val)
      map_add' := fun η₁ η₂ => by
        ext s
        exact intervalIntegral.integral_add
          ((η₁.continuous.comp continuous_clampOdeUnitIcc).intervalIntegrable 0 (s : ℝ))
          ((η₂.continuous.comp continuous_clampOdeUnitIcc).intervalIntegrable 0 (s : ℝ))
      map_smul' := fun c η => by
        ext s
        exact intervalIntegral.integral_smul c _ }
    1
    (fun η => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg η)).mpr fun s => ?_
      have hs_abs : |(s : ℝ) - 0| ≤ 1 := by
        rw [sub_zero, abs_le]; exact s.2
      calc ‖∫ τ in (0 : ℝ)..(s : ℝ), η (clampOdeUnitIcc τ)‖
          ≤ ‖η‖ * |(s : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ =>
              BoundedContinuousFunction.norm_coe_le_norm η (clampOdeUnitIcc τ)
        _ ≤ ‖η‖ * 1 := mul_le_mul_of_nonneg_left hs_abs (norm_nonneg η)
        _ = ‖η‖ := mul_one _)

@[simp] lemma volterraOdeCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (η : OdePath E) (s : OdeUnitIcc) :
    volterraOdeCLM E η s = ∫ τ in (0 : ℝ)..(s : ℝ), η (clampOdeUnitIcc τ) := rfl

/-- Pointwise CLM application `(A, δ) ↦ (s ↦ A s (δ s))` for fixed `A : OdePath (E →L[ℝ] W)`. -/
def applyOdePathInner {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : OdePath (E →L[ℝ] W)) : OdePath E →L[ℝ] OdePath W :=
  LinearMap.mkContinuous
    { toFun := fun δ =>
        mkOdePath (fun s => (A s) (δ s))
          (isBoundedBilinearMap_apply.continuous.comp (A.continuous.prodMk δ.continuous))
      map_add' := fun δ₁ δ₂ => by ext s; exact map_add (A s) (δ₁ s) (δ₂ s)
      map_smul' := fun c δ => by ext s; exact map_smul (A s) c (δ s) }
    ‖A‖
    (fun δ => by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg δ))).mpr
        fun s => ?_
      calc ‖(A s) (δ s)‖ ≤ ‖A s‖ * ‖δ s‖ := ContinuousLinearMap.le_opNorm (A s) (δ s)
        _ ≤ ‖A‖ * ‖δ‖ :=
          mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A s)
            (BoundedContinuousFunction.norm_coe_le_norm δ s) (norm_nonneg _) (norm_nonneg A))

/-- Pointwise CLM application `OdePath (E →L[ℝ] W) →L[ℝ] (OdePath E →L[ℝ] OdePath W)`. -/
def applyOdePathCLM (E W : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    OdePath (E →L[ℝ] W) →L[ℝ] (OdePath E →L[ℝ] OdePath W) :=
  LinearMap.mkContinuous
    { toFun := applyOdePathInner
      map_add' := fun A₁ A₂ => by ext δ s; rfl
      map_smul' := fun c A => by ext δ s; rfl }
    1
    (fun A => by
      rw [one_mul]
      dsimp [applyOdePathInner]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _)

@[simp] lemma applyOdePathCLM_apply {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : OdePath (E →L[ℝ] W)) (δ : OdePath E) (s : OdeUnitIcc) :
    applyOdePathCLM E W A δ s = (A s) (δ s) := rfl

/-- Postcomposition `γ ↦ G ∘ γ` on `OdePath E` for continuous `G : E → W`. -/
def postCompOdePath {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : E → W) (hG : Continuous G) (γ : OdePath E) : OdePath W :=
  mkOdePath (fun s => G (γ s)) (hG.comp γ.continuous)

@[simp] lemma postCompOdePath_apply {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : E → W) (hG : Continuous G) (γ : OdePath E) (s : OdeUnitIcc) :
    postCompOdePath G hG γ s = G (γ s) := rfl

private lemma continuous_postCompOdePath {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : E → W) (hG : Continuous G) :
    Continuous (postCompOdePath G hG) := by
  rw [Metric.continuous_iff]
  intro γ₀ ε hε
  let R : ℝ := ‖γ₀‖ + 1
  have huc : UniformContinuousOn G (closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hG.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ₀, hδ₀, hG_uc⟩
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun γ hdist => ?_⟩
  have hd_lt1 : dist γ γ₀ < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd_ltδ : dist γ γ₀ < δ₀ := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun s => ?_)
    (half_lt_self hε)
  have hγ₀_mem : γ₀ s ∈ closedBall (0 : E) R := by
    rw [mem_closedBall_zero_iff]
    exact le_trans (BoundedContinuousFunction.norm_coe_le_norm γ₀ s) (by dsimp [R]; linarith)
  have hds : dist (γ s) (γ₀ s) ≤ dist γ γ₀ := by
    simp only [dist_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (γ - γ₀) s
  have hγ_mem : γ s ∈ closedBall (0 : E) R := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖γ s - γ₀ s‖ < 1 := by rw [← dist_eq_norm]; exact lt_of_le_of_lt hds hd_lt1
    have h2 : ‖γ s‖ ≤ ‖γ₀ s‖ + ‖γ s - γ₀ s‖ := norm_le_insert' (γ s) (γ₀ s)
    have h3 : ‖γ₀ s‖ ≤ ‖γ₀‖ := BoundedContinuousFunction.norm_coe_le_norm γ₀ s
    dsimp [R]; linarith
  have hlt : dist (γ s) (γ₀ s) < δ₀ := lt_of_le_of_lt hds hd_ltδ
  have hG_lt := hG_uc (γ s) hγ_mem (γ₀ s) hγ₀_mem hlt
  rw [dist_eq_norm] at hG_lt
  exact hG_lt.le

private lemma hasFDerivAt_postCompOdePath {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : E → W} (hG : ContDiff ℝ 1 G) (γ₀ : OdePath E) :
    HasFDerivAt (postCompOdePath G hG.continuous)
      (applyOdePathCLM E W (postCompOdePath (fderiv ℝ G) (hG.continuous_fderiv one_ne_zero) γ₀))
      γ₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let R : ℝ := ‖γ₀‖ + 1
  have hdf_cont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have huc : UniformContinuousOn (fderiv ℝ G) (closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hdf_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc c hc with ⟨δ₀, hδ₀, hdf_uc⟩
  filter_upwards [Metric.ball_mem_nhds γ₀ (lt_min zero_lt_one hδ₀)] with γ hγ
  have hd_lt1 : ‖γ - γ₀‖ < 1 := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.mp hγ) (min_le_left _ _)
  have hd_ltδ : ‖γ - γ₀‖ < δ₀ := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.mp hγ) (min_le_right _ _)
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg _))).mpr fun s => ?_
  have hγ₀_mem : γ₀ s ∈ closedBall (0 : E) R := by
    rw [mem_closedBall_zero_iff]
    exact le_trans (BoundedContinuousFunction.norm_coe_le_norm γ₀ s) (by dsimp [R]; linarith)
  have hds : ‖γ s - γ₀ s‖ ≤ ‖γ - γ₀‖ := BoundedContinuousFunction.norm_coe_le_norm (γ - γ₀) s
  have hγ_mem : γ s ∈ closedBall (0 : E) R := by
    rw [mem_closedBall_zero_iff]
    have h2 : ‖γ s‖ ≤ ‖γ₀ s‖ + ‖γ s - γ₀ s‖ := norm_le_insert' (γ s) (γ₀ s)
    have h3 : ‖γ₀ s‖ ≤ ‖γ₀‖ := BoundedContinuousFunction.norm_coe_le_norm γ₀ s
    dsimp [R]; linarith
  let H_s : E → W := fun z => G z - fderiv ℝ G (γ₀ s) z
  have hseg_sub : segment ℝ (γ₀ s) (γ s) ⊆ closedBall (0 : E) R :=
    (convex_closedBall (0 : E) R).segment_subset hγ₀_mem hγ_mem
  have hH_deriv : ∀ z ∈ segment ℝ (γ₀ s) (γ s),
      HasFDerivWithinAt H_s (fderiv ℝ G z - fderiv ℝ G (γ₀ s)) (segment ℝ (γ₀ s) (γ s)) z := by
    intro z _
    have hdG : DifferentiableAt ℝ G z := hG.differentiable one_ne_zero z
    exact (hdG.hasFDerivAt.sub (fderiv ℝ G (γ₀ s)).hasFDerivAt).hasFDerivWithinAt
  have hH_bound : ∀ z ∈ segment ℝ (γ₀ s) (γ s), ‖fderiv ℝ G z - fderiv ℝ G (γ₀ s)‖ ≤ c := by
    intro z hz
    have hz_ball : z ∈ closedBall (0 : E) R := hseg_sub hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hdiff : (a • γ₀ s + b • γ s) - γ₀ s = b • (γ s - γ₀ s) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, sub_smul, one_smul, smul_sub]
      abel
    have hb_le1 : b ≤ 1 := by linarith
    have hdist_z : dist (a • γ₀ s + b • γ s) (γ₀ s) < δ₀ := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      calc b * ‖γ s - γ₀ s‖ ≤ 1 * ‖γ s - γ₀ s‖ :=
            mul_le_mul_of_nonneg_right hb_le1 (norm_nonneg _)
        _ = ‖γ s - γ₀ s‖ := one_mul _
        _ ≤ ‖γ - γ₀‖ := hds
        _ < δ₀ := hd_ltδ
    have hlt := hdf_uc _ hz_ball _ hγ₀_mem hdist_z
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hmvt := (convex_segment (γ₀ s) (γ s)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hH_deriv hH_bound (left_mem_segment ℝ (γ₀ s) (γ s)) (right_mem_segment ℝ (γ₀ s) (γ s))
  have hH_val : H_s (γ s) - H_s (γ₀ s) =
      G (γ s) - G (γ₀ s) - (fderiv ℝ G (γ₀ s)) (γ s - γ₀ s) := by
    dsimp [H_s]
    rw [map_sub]
    abel
  rw [hH_val] at hmvt
  simp only [BoundedContinuousFunction.sub_apply, postCompOdePath_apply, applyOdePathCLM_apply]
  calc ‖G (γ s) - G (γ₀ s) - (fderiv ℝ G (γ₀ s)) (γ s - γ₀ s)‖
      ≤ c * ‖γ s - γ₀ s‖ := hmvt
    _ ≤ c * ‖γ - γ₀‖ := mul_le_mul_of_nonneg_left hds hc.le

private lemma contDiff_nat_postCompOdePath {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (k : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {G : E → W} (hG : ContDiff ℝ (k : ℕ∞) G),
      ContDiff ℝ (k : ℕ∞) (postCompOdePath G hG.continuous) := by
  induction k with
  | zero =>
      intro W _ _ G hG
      exact contDiff_zero.mpr (continuous_postCompOdePath G hG.continuous)
  | succ k ih =>
      intro W _ _ G hG
      have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_cast; omega)
      have hfd : ∀ γ : OdePath E,
          HasFDerivAt (postCompOdePath G hG.continuous)
            (applyOdePathCLM E W
              (postCompOdePath (fderiv ℝ G) (hG1.continuous_fderiv one_ne_zero) γ)) γ :=
        hasFDerivAt_postCompOdePath hG1
      have hfderiv_eq :
          fderiv ℝ (postCompOdePath G hG.continuous) =
            (applyOdePathCLM E W) ∘
              postCompOdePath (fderiv ℝ G) (hG1.continuous_fderiv one_ne_zero) := by
        ext γ δ s
        exact congr_arg (fun L => L δ s) (hfd γ).fderiv
      have hG_succ : ContDiff ℝ ((k : ℕ∞ω) + 1) G := by
        simpa [Nat.cast_add, Nat.cast_one] using hG
      have hdf_k : ContDiff ℝ (k : ℕ∞) (fderiv ℝ G) :=
        (contDiff_succ_iff_fderiv.mp hG_succ).2.2
      have hpost_df : ContDiff ℝ (k : ℕ∞)
          (postCompOdePath (fderiv ℝ G) (hG1.continuous_fderiv one_ne_zero)) :=
        ih hdf_k
      have hcomp_df : ContDiff ℝ (k : ℕ∞) (fderiv ℝ (postCompOdePath G hG.continuous)) := by
        rw [hfderiv_eq]
        exact (applyOdePathCLM E W).contDiff.comp hpost_df
      have h_res : ContDiff ℝ ((k : ℕ∞ω) + 1) (postCompOdePath G hG.continuous) :=
        contDiff_succ_iff_fderiv.mpr
          ⟨fun γ => (hfd γ).differentiableAt, fun hω => by simp at hω, hcomp_df⟩
      simpa [Nat.cast_add, Nat.cast_one] using h_res

/-- The `ω`-lemma on `OdePath E`: postcomposition by any globally `C^∞` map `G : E → W` on
a proper real normed space `E` is `C^∞` on `OdePath E` (`0 sorry`). -/
lemma contDiff_postCompOdePath {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : E → W} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (postCompOdePath G hG.continuous) :=
  contDiff_infty.mpr fun k => contDiff_nat_postCompOdePath k (hG.of_le (by simp))

/-- Smooth global extension of a `C^∞` vector field `F` on an open set `Ω_E` around `x₀ ∈ Ω_E`,
agreeing with `F` on `closedBall x₀ rIn` and supported inside `ball x₀ rOut ⊆ Ω_E` (`0 sorry`). -/
lemma exists_global_contDiff_cutoff_vecField {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω_E : Set E} (hOpen : IsOpen Ω_E) {F : E → E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω_E)
    {x₀ : E} (hx₀ : x₀ ∈ Ω_E) :
    ∃ (rIn : ℝ) (F_χ : E → E),
      0 < rIn ∧
      closedBall x₀ rIn ⊆ Ω_E ∧
      ContDiff ℝ (⊤ : ℕ∞) F_χ ∧
      (∀ x ∈ closedBall x₀ rIn, F_χ x = F x) := by
  rcases Metric.isOpen_iff.mp hOpen x₀ hx₀ with ⟨R₀, hR₀, hball_sub⟩
  let rIn : ℝ := R₀ / 3
  let rOut : ℝ := 2 * R₀ / 3
  have hrIn : 0 < rIn := by dsimp [rIn]; positivity
  have hrIn_lt : rIn < rOut := by dsimp [rIn, rOut]; linarith
  have hcball_out : closedBall x₀ rOut ⊆ Ω_E :=
    Subset.trans (closedBall_subset_ball (by dsimp [rOut]; linarith)) hball_sub
  have hcball_in : closedBall x₀ rIn ⊆ Ω_E :=
    Subset.trans (closedBall_subset_closedBall hrIn_lt.le) hcball_out
  let φ : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hrIn_lt⟩
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) (φ : E → ℝ) :=
    contDiff_const.contDiffBump contDiff_const contDiff_const contDiff_id
  let F_χ : E → E := fun x => φ x • F x
  have hFχ_on_Ω : ContDiffOn ℝ (⊤ : ℕ∞) F_χ Ω_E :=
    hφ_sm.contDiffOn.smul hF
  have hOpen_ext : IsOpen (closedBall x₀ rOut)ᶜ := isClosed_closedBall.isOpen_compl
  have hFχ_zero_ext : ∀ x ∈ (closedBall x₀ rOut)ᶜ, F_χ x = 0 := by
    intro x hx
    have hge : φ.rOut ≤ dist x x₀ := by
      have hnot : ¬ dist x x₀ ≤ rOut := by simpa [mem_closedBall] using hx
      dsimp [φ]; linarith
    dsimp [F_χ]
    rw [φ.zero_of_le_dist hge, zero_smul]
  have hFχ_on_ext : ContDiffOn ℝ (⊤ : ℕ∞) F_χ (closedBall x₀ rOut)ᶜ :=
    (contDiffOn_const (c := (0 : E))).congr hFχ_zero_ext
  have hFχ_sm : ContDiff ℝ (⊤ : ℕ∞) F_χ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω_E
    · exact hFχ_on_Ω.contDiffAt (hOpen.mem_nhds hx)
    · have hx_ext : x ∈ (closedBall x₀ rOut)ᶜ := fun h => hx (hcball_out h)
      exact hFχ_on_ext.contDiffAt (hOpen_ext.mem_nhds hx_ext)
  refine ⟨rIn, F_χ, hrIn, hcball_in, hFχ_sm, fun x hx => ?_⟩
  dsimp [F_χ]
  rw [φ.one_of_mem_closedBall hx, one_smul]

/-- **Pointwise `C^∞` Local ODE Flow Theorem via Banach Inverse Function Theorem (`0 sorry`)**:
For any `C^∞` vector field `F : E → E` on an open subset `Ω_E` of a finite-dimensional real
inner-product space `E` and any `x₀ ∈ Ω_E`, there exist `ε > 0`, `δ > 0`, and a smooth local flow
`ϕ : ℝ → E → E` on `Ioo (-ε) ε ×ˢ ball x₀ δ` solving `(d/dt) ϕ(t, x) = F(ϕ(t, x))`, `ϕ(0, x) = x`
with `ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ϕ) (Ioo (-ε) ε ×ˢ ball x₀ δ)`. -/
theorem exists_contDiffOn_ode_flow_nhds {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω_E : Set E} (hOpen : IsOpen Ω_E) {F : E → E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω_E)
    {x₀ : E} (hx₀ : x₀ ∈ Ω_E) :
    ∃ (ε δ : ℝ) (ϕ : ℝ → E → E),
      0 < ε ∧ 0 < δ ∧
      ball x₀ δ ⊆ Ω_E ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ϕ) (Ioo (-ε) ε ×ˢ ball x₀ δ) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ ball x₀ δ, ϕ t x ∈ Ω_E) ∧
      (∀ x ∈ ball x₀ δ, ϕ 0 x = x) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ ball x₀ δ, HasDerivAt (fun s => ϕ s x) (F (ϕ t x)) t) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases exists_global_contDiff_cutoff_vecField hOpen hF hx₀ with
    ⟨rIn, F_χ, hrIn, hcball_in, hFχ_sm, hFχ_eq⟩
  let X := OdePath E
  let P := ℝ × E
  let H_op : X → X := fun γ => volterraOdeCLM E (postCompOdePath F_χ hFχ_sm.continuous γ)
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) H_op :=
    (volterraOdeCLM E).contDiff.comp (contDiff_postCompOdePath hFχ_sm)
  let Φ : P × X → X := fun u => u.2 - constOdePathCLM E u.1.2 - u.1.1 • H_op u.2
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have c_γ : ContDiff ℝ (⊤ : ℕ∞) (fun u : P × X => u.2) := contDiff_snd
    have c_x : ContDiff ℝ (⊤ : ℕ∞) (fun u : P × X => constOdePathCLM E u.1.2) :=
      (constOdePathCLM E).contDiff.comp (contDiff_snd.comp contDiff_fst)
    have c_t : ContDiff ℝ (⊤ : ℕ∞) (fun u : P × X => u.1.1) :=
      contDiff_fst.comp contDiff_fst
    exact (c_γ.sub c_x).sub (c_t.smul (hH_sm.comp contDiff_snd))
  let Φ_prod : P × X → P × X := fun u => (u.1, Φ u)
  have hPi_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_prod := contDiff_fst.prodMk hΦ_sm
  let γ₀ : X := constOdePathCLM E x₀
  let u₀ : P × X := ((0, x₀), γ₀)
  have hΦ_u0 : Φ u₀ = 0 := by
    dsimp [Φ, u₀, γ₀]
    rw [zero_smul, sub_zero, sub_self]
  have hPi_u0 : Φ_prod u₀ = ((0, x₀), 0) := Prod.ext rfl hΦ_u0
  -- Explicit derivative of Φ_prod at u₀ and Banach-space ContinuousLinearEquiv inverse
  let L_t : P × X →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ P X)
  let L_x : P × X →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ P X)
  let L_Φ : P × X →L[ℝ] X :=
    ContinuousLinearMap.snd ℝ P X - (constOdePathCLM E).comp L_x - L_t.smulRight (H_op γ₀)
  have hdΦ : HasFDerivAt Φ L_Φ u₀ := by
    have d1 : HasFDerivAt (fun u : P × X => u.2) (ContinuousLinearMap.snd ℝ P X) u₀ :=
      (ContinuousLinearMap.snd ℝ P X).hasFDerivAt
    have d2 : HasFDerivAt (fun u : P × X => constOdePathCLM E u.1.2)
        ((constOdePathCLM E).comp L_x) u₀ :=
      ((constOdePathCLM E).comp L_x).hasFDerivAt
    have dt : HasFDerivAt (fun u : P × X => u.1.1) L_t u₀ := L_t.hasFDerivAt
    have hdH₀ : HasFDerivAt H_op (fderiv ℝ H_op γ₀) γ₀ :=
      (hH_sm.differentiable (by simp) γ₀).hasFDerivAt
    have dH : HasFDerivAt (fun u : P × X => H_op u.2)
        ((fderiv ℝ H_op γ₀).comp (ContinuousLinearMap.snd ℝ P X)) u₀ :=
      HasFDerivAt.comp (g := H_op) (f := fun u : P × X => u.2) u₀ hdH₀
        (ContinuousLinearMap.snd ℝ P X).hasFDerivAt
    have d3 := dt.smul dH
    change HasFDerivAt (fun u : P × X => u.1.1 • H_op u.2)
      ((0 : ℝ) • ((fderiv ℝ H_op γ₀).comp (ContinuousLinearMap.snd ℝ P X)) +
        L_t.smulRight (H_op γ₀)) u₀ at d3
    rw [zero_smul, zero_add] at d3
    exact (d1.sub d2).sub d3
  let L_Pi : P × X →L[ℝ] P × X := (ContinuousLinearMap.fst ℝ P X).prod L_Φ
  have hdPi : HasFDerivAt Φ_prod L_Pi u₀ :=
    (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.prodMk hdΦ
  let A_shift : P →L[ℝ] X :=
    (constOdePathCLM E).comp (ContinuousLinearMap.snd ℝ ℝ E) +
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (H_op γ₀)
  let L_Pi_inv : P × X →L[ℝ] P × X :=
    (ContinuousLinearMap.fst ℝ P X).prod
      (ContinuousLinearMap.snd ℝ P X + A_shift.comp (ContinuousLinearMap.fst ℝ P X))
  let L_Pi_equiv : (P × X) ≃L[ℝ] (P × X) :=
    ContinuousLinearEquiv.equivOfInverse L_Pi L_Pi_inv
      (fun ⟨⟨t, x⟩, γ⟩ => by
        refine Prod.ext rfl ?_
        change (γ - constOdePathCLM E x - t • H_op γ₀) +
          (constOdePathCLM E x + t • H_op γ₀) = γ
        abel)
      (fun ⟨⟨t, x⟩, γ⟩ => by
        refine Prod.ext rfl ?_
        change (γ + (constOdePathCLM E x + t • H_op γ₀)) -
          constOdePathCLM E x - t • H_op γ₀ = γ
        abel)
  have hL_coe : (L_Pi_equiv : P × X →L[ℝ] P × X) = L_Pi :=
    ContinuousLinearMap.ext fun _ => rfl
  have hdPi_equiv : HasFDerivAt Φ_prod (L_Pi_equiv : P × X →L[ℝ] P × X) u₀ := by
    rwa [hL_coe]
  -- Apply Banach-space ContDiff Inverse Function Theorem on an open neighborhood where DΦ_prod is invertible
  have hPi_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_prod u₀ := hPi_sm.contDiffAt
  let e₀ := hPi_at.toOpenPartialHomeomorph Φ_prod hdPi_equiv (by simp)
  have hgood : (fderiv ℝ Φ_prod u₀).IsInvertible := ⟨L_Pi_equiv, hdPi_equiv.fderiv.symm⟩
  have hev_inv : ∀ᶠ u in 𝓝 u₀, (fderiv ℝ Φ_prod u).IsInvertible :=
    ((hPi_sm.continuous_fderiv (by simp)).continuousAt.tendsto).eventually hgood.eventually_nhds
  rcases _root_.mem_nhds_iff.mp hev_inv with ⟨W_inv, hW_sub, hOpenW, hu₀_W⟩
  let e := e₀.restrOpen W_inv hOpenW
  have hu₀_src : u₀ ∈ e.source :=
    ⟨hPi_at.mem_toOpenPartialHomeomorph_source hdPi_equiv (by simp), hu₀_W⟩
  have hv₀_tgt : (((0 : ℝ), x₀), (0 : X)) ∈ e.target := by
    have hm := e.map_source hu₀_src
    change Φ_prod u₀ ∈ e.target at hm
    rwa [hPi_u0] at hm
  have he_symm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (e.symm : P × X → P × X) e.target := by
    intro q hq
    have hy : e.symm q ∈ e.source := e.map_target hq
    rcases hW_sub hy.2 with ⟨Q_equiv, hQ⟩
    have hdy : HasFDerivAt (e : P × X → P × X) (Q_equiv : P × X →L[ℝ] P × X) (e.symm q) := by
      change HasFDerivAt Φ_prod (Q_equiv : P × X →L[ℝ] P × X) (e.symm q)
      rw [hQ]
      exact (hPi_sm.differentiable (by simp) (e.symm q)).hasFDerivAt
    exact (e.contDiffAt_symm hq hdy hPi_sm.contDiffAt).contDiffWithinAt
  have he_symm_u0 : e.symm ((0, x₀), 0) = u₀ := by
    rw [← hPi_u0]; exact e.left_inv hu₀_src
  -- Implicit solution map Ψ(p) := (e.symm (p, 0)).2 on O_P := {p | (p, 0) ∈ e.target}
  let ins0 : P →L[ℝ] P × X := ContinuousLinearMap.inl ℝ P X
  let O_P : Set P := ins0 ⁻¹' e.target
  have hOpen_OP : IsOpen O_P := e.open_target.preimage ins0.continuous
  have hp0_OP : ((0 : ℝ), x₀) ∈ O_P := hv₀_tgt
  let Ψ : P → X := fun p => (e.symm (ins0 p)).2
  have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ O_P :=
    contDiff_snd.comp_contDiffOn (he_symm_sm.comp ins0.contDiff.contDiffOn fun _ hp => hp)
  have hΨ_p0 : Ψ (0, x₀) = γ₀ := by
    change (e.symm ((0, x₀), 0)).2 = γ₀
    rw [he_symm_u0]
  have hΨ_spec : ∀ p ∈ O_P, (p, Ψ p) ∈ e.source ∧ Φ (p, Ψ p) = 0 := by
    intro p hp
    have hsrc : e.symm (p, 0) ∈ e.source := e.map_target hp
    have hrinv : Φ_prod (e.symm (p, 0)) = (p, 0) := e.right_inv hp
    have hp1 : (e.symm (p, 0)).1 = p := congr_arg Prod.fst hrinv
    have heq_pair : e.symm (p, 0) = (p, Ψ p) := Prod.ext hp1 rfl
    rw [heq_pair] at hsrc hrinv
    exact ⟨hsrc, congr_arg Prod.snd hrinv⟩
  have hΨ_uniq : ∀ p ∈ O_P, ∀ η : X, (p, η) ∈ e.source → Φ (p, η) = 0 → η = Ψ p := by
    intro p hp η hsrc hΦ0
    have hPi_eq : e (p, η) = (p, 0) := Prod.ext rfl hΦ0
    have h1 : (p, η) = e.symm (p, 0) := by
      rw [← hPi_eq, e.left_inv hsrc]
    exact congr_arg Prod.snd h1
  -- Choose a ball radius r_src > 0 inside e.source ∩ {‖γ - γ₀‖ < rIn} around u₀
  have hr_ball_nhds : Metric.ball u₀ rIn ∩ e.source ∈ 𝓝 u₀ :=
    Filter.inter_mem (Metric.ball_mem_nhds u₀ hrIn) (e.open_source.mem_nhds hu₀_src)
  rcases Metric.mem_nhds_iff.mp hr_ball_nhds with ⟨r_src, hr_src_pos, hr_src_sub⟩
  -- By continuity of Ψ at (0, x₀), pick ε₀ > 0 and δ > 0 so Icc (-ε₀, ε₀) × ball x₀ δ ⊆ O_P
  -- and ‖p - (0, x₀)‖ < r_src / 2 and ‖Ψ p - γ₀‖ < r_src / 2
  have hΨ_contAt : ContinuousAt Ψ (0, x₀) :=
    (hΨ_sm.contDiffAt (hOpen_OP.mem_nhds hp0_OP)).continuousAt
  have hpre_nhds : O_P ∩ Ψ ⁻¹' Metric.ball γ₀ (r_src / 2) ∩
      Metric.ball ((0 : ℝ), x₀) (min (r_src / 2) rIn) ∈ 𝓝 ((0 : ℝ), x₀) :=
    Filter.inter_mem
      (Filter.inter_mem (hOpen_OP.mem_nhds hp0_OP)
        (hΨ_contAt.preimage_mem_nhds (by
          rw [hΨ_p0]; exact Metric.ball_mem_nhds γ₀ (half_pos hr_src_pos))))
      (Metric.ball_mem_nhds _ (lt_min (half_pos hr_src_pos) hrIn))
  rcases Metric.mem_nhds_iff.mp hpre_nhds with ⟨ρ, hρ_pos, hρ_sub⟩
  let T₁ : ℝ := ρ / 2
  let ε : ℝ := T₁
  let δ : ℝ := ρ / 2
  have hT₁_pos : 0 < T₁ := half_pos hρ_pos
  have hδ_pos : 0 < δ := half_pos hρ_pos
  have hbox_ball : ∀ {t : ℝ} {x : E}, |t| ≤ T₁ → x ∈ ball x₀ δ →
      (t, x) ∈ Metric.ball ((0 : ℝ), x₀) ρ := by
    intro t x ht hx
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, lt_trans (mem_ball.mp hx) (by dsimp [δ]; linarith)⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ht (by dsimp [T₁]; linarith)
  have hball_δ_Ω : ball x₀ δ ⊆ Ω_E := by
    intro x hx
    have hmem := hρ_sub (hbox_ball (by rw [abs_zero]; exact hT₁_pos.le) hx)
    have hdx : dist x x₀ < rIn := by
      have h1 : dist ((0 : ℝ), x) ((0 : ℝ), x₀) < min (r_src / 2) rIn := mem_ball.mp hmem.2
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h1 (min_le_right _ _))
    exact hcball_in (ball_subset_closedBall hdx)
  let s_one : OdeUnitIcc := ⟨1, by norm_num, by norm_num⟩
  let ev1 : X →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun γ => γ s_one
        map_add' := fun γ₁ γ₂ => rfl
        map_smul' := fun c γ => rfl }
      1
      (fun γ => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm γ s_one)
  let ϕ : ℝ → E → E := fun t x => ev1 (Ψ (t, x))
  have hdom_OP : Ioo (-ε) ε ×ˢ ball x₀ δ ⊆ O_P := by
    intro ⟨t, x⟩ ⟨ht, hx⟩
    exact (hρ_sub (hbox_ball (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) hx)).1.1
  have hϕ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ϕ) (Ioo (-ε) ε ×ˢ ball x₀ δ) :=
    ev1.contDiff.comp_contDiffOn (hΨ_sm.mono hdom_OP)
  -- Rescaling identity: for |t| < T₁ and x ∈ ball x₀ δ, Ψ (t, x) s = Ψ (T₁, x) ((t / T₁) * s)
  have hrescale : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ ball x₀ δ,
      ϕ t x = Ψ (T₁, x) (clampOdeUnitIcc (t / T₁)) ∧
      ‖ϕ t x - x₀‖ < rIn := by
    intro t ht x hx
    have ht_abs : |t| < T₁ := abs_lt.mpr ht
    have hT1_x := hρ_sub (hbox_ball (by rw [abs_of_pos hT₁_pos]) hx)
    have htx := hρ_sub (hbox_ball ht_abs.le hx)
    have hT1_OP : (T₁, x) ∈ O_P := hT1_x.1.1
    have htx_OP : (t, x) ∈ O_P := htx.1.1
    have hΨT1_dist : dist (Ψ (T₁, x)) γ₀ < r_src / 2 := mem_ball.mp hT1_x.1.2
    have htx_dist : dist (t, x) ((0 : ℝ), x₀) < r_src / 2 :=
      lt_of_lt_of_le (mem_ball.mp htx.2) (min_le_left _ _)
    let c : ℝ := t / T₁
    have hc_abs : |c| < 1 := by
      dsimp [c]; rw [abs_div, abs_of_pos hT₁_pos]; exact (div_lt_one hT₁_pos).mpr ht_abs
    let η : X :=
      mkOdePath (fun s => Ψ (T₁, x) (clampOdeUnitIcc (c * (s : ℝ))))
        ((Ψ (T₁, x)).continuous.comp
          (continuous_clampOdeUnitIcc.comp (continuous_const.mul continuous_subtype_val)))
    have hη_dist : dist η γ₀ < r_src / 2 := by
      rw [dist_eq_norm] at hΨT1_dist ⊢
      refine lt_of_le_of_lt
        ((BoundedContinuousFunction.norm_le (norm_nonneg (Ψ (T₁, x) - γ₀))).mpr fun s => ?_)
        hΨT1_dist
      exact BoundedContinuousFunction.norm_coe_le_norm (Ψ (T₁, x) - γ₀)
        (clampOdeUnitIcc (c * (s : ℝ)))
    have hpair_ball : ((t, x), η) ∈ Metric.ball u₀ r_src := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_trans htx_dist (by linarith), lt_trans hη_dist (by linarith)⟩
    have hpair_src : ((t, x), η) ∈ e.source := (hr_src_sub hpair_ball).2
    have hT1_eq : Φ ((T₁, x), Ψ (T₁, x)) = 0 := (hΨ_spec (T₁, x) hT1_OP).2
    have hT1_pt : ∀ u_s : OdeUnitIcc,
        Ψ (T₁, x) u_s = x + T₁ • ∫ τ in (0 : ℝ)..(u_s : ℝ),
          F_χ (Ψ (T₁, x) (clampOdeUnitIcc τ)) := by
      intro u_s
      have h0 : Φ ((T₁, x), Ψ (T₁, x)) u_s = 0 := by rw [hT1_eq]; rfl
      change Ψ (T₁, x) u_s - x -
        T₁ • (∫ τ in (0 : ℝ)..(u_s : ℝ), F_χ (Ψ (T₁, x) (clampOdeUnitIcc τ))) = 0 at h0
      exact sub_eq_zero.mp (by simpa [sub_sub] using h0)
    have hcs_mem : ∀ s : OdeUnitIcc, c * (s : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
      intro s
      refine Set.mem_Icc.mpr (abs_le.mp ?_)
      rw [abs_mul]
      have hs1 : |(s : ℝ)| ≤ 1 := abs_le.mpr s.2
      calc |c| * |(s : ℝ)| ≤ 1 * 1 :=
            mul_le_mul hc_abs.le hs1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hΦ_η : Φ ((t, x), η) = 0 := by
      ext s
      change η s - x - t • (∫ τ in (0 : ℝ)..(s : ℝ), F_χ (η (clampOdeUnitIcc τ))) = 0
      have hclamp_cs : (clampOdeUnitIcc (c * (s : ℝ)) : ℝ) = c * (s : ℝ) := by
        rw [clampOdeUnitIcc_eq_of_mem (hcs_mem s)]
      have hη_s : η s = x + T₁ • ∫ u in (0 : ℝ)..(c * (s : ℝ)),
          F_χ (Ψ (T₁, x) (clampOdeUnitIcc u)) := by
        change Ψ (T₁, x) (clampOdeUnitIcc (c * (s : ℝ))) = _
        simpa [hclamp_cs] using hT1_pt (clampOdeUnitIcc (c * (s : ℝ)))
      by_cases hc0 : c = 0
      · have ht0 : t = 0 := by
          dsimp [c] at hc0
          exact (div_eq_zero_iff.mp hc0).resolve_right hT₁_pos.ne'
        rw [hη_s, hc0, zero_mul, intervalIntegral.integral_same, smul_zero, add_zero,
          ht0, zero_smul, sub_zero, sub_self]
      · have hint_scale :
            (∫ τ in (0 : ℝ)..(s : ℝ), F_χ (η (clampOdeUnitIcc τ))) =
              c⁻¹ • ∫ u in (0 : ℝ)..(c * (s : ℝ)), F_χ (Ψ (T₁, x) (clampOdeUnitIcc u)) := by
          have hcongr :
              (∫ τ in (0 : ℝ)..(s : ℝ), F_χ (η (clampOdeUnitIcc τ))) =
                ∫ τ in (0 : ℝ)..(s : ℝ), F_χ (Ψ (T₁, x) (clampOdeUnitIcc (c * τ))) := by
            refine intervalIntegral.integral_congr fun τ hτ => ?_
            have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 :=
              uIcc_subset_Icc (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) s.2 hτ
            rw [clampOdeUnitIcc_eq_of_mem hτ_mem]
            rfl
          rw [hcongr]
          have hcomp := intervalIntegral.integral_comp_mul_left
            (fun u => F_χ (Ψ (T₁, x) (clampOdeUnitIcc u))) hc0 (a := (0 : ℝ)) (b := (s : ℝ))
          simpa [mul_zero] using hcomp
        have ht_eq : t = c * T₁ := by dsimp [c]; exact (div_mul_cancel₀ t hT₁_pos.ne').symm
        rw [hη_s, hint_scale, smul_smul, ht_eq]
        have hmul : (c * T₁) * c⁻¹ = T₁ := by field_simp [hc0]
        rw [hmul]
        abel
    have hη_eq : η = Ψ (t, x) := hΨ_uniq (t, x) htx_OP η hpair_src hΦ_η
    have hϕ_eq : ϕ t x = Ψ (T₁, x) (clampOdeUnitIcc (t / T₁)) := by
      change ev1 (Ψ (t, x)) = _
      rw [← hη_eq]
      change Ψ (T₁, x) (clampOdeUnitIcc (c * (s_one : ℝ))) = _
      have hs1_coe : (s_one : ℝ) = 1 := rfl
      rw [hs1_coe, mul_one]
    have hnorm_in : ‖ϕ t x - x₀‖ < rIn := by
      have h1 : ‖η - γ₀‖ < rIn := by
        have hb : ((t, x), η) ∈ Metric.ball u₀ rIn := (hr_src_sub hpair_ball).1
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hb
        have hb2 : dist η γ₀ < rIn := hb.2
        rwa [dist_eq_norm] at hb2
      have h2 : ‖η s_one - x₀‖ ≤ ‖η - γ₀‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (η - γ₀) s_one
      have h3 : η s_one = ϕ t x := by
        rw [hη_eq]; rfl
      rw [← h3]
      exact lt_of_le_of_lt h2 h1
    exact ⟨hϕ_eq, hnorm_in⟩
  refine ⟨ε, δ, ϕ, hT₁_pos, hδ_pos, hball_δ_Ω, hϕ_sm, ?_, ?_, ?_⟩
  · intro t ht x hx
    have hin := (hrescale t ht x hx).2
    exact hcball_in (mem_closedBall_iff_norm.mpr hin.le)
  · intro x hx
    have h0_in : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hT₁_pos⟩
    have hT1_OP : (T₁, x) ∈ O_P := (hρ_sub (hbox_ball (by rw [abs_of_pos hT₁_pos]) hx)).1.1
    have h0_eq := (hrescale 0 h0_in x hx).1
    rw [zero_div] at h0_eq
    have hT1_0 : Ψ (T₁, x) (clampOdeUnitIcc 0) = x := by
      have h0 : Φ ((T₁, x), Ψ (T₁, x)) (clampOdeUnitIcc 0) = 0 := by
        rw [(hΨ_spec (T₁, x) hT1_OP).2]; rfl
      change Ψ (T₁, x) (clampOdeUnitIcc 0) - x -
        T₁ • (∫ τ in (0 : ℝ)..(clampOdeUnitIcc 0 : ℝ),
          F_χ (Ψ (T₁, x) (clampOdeUnitIcc τ))) = 0 at h0
      have hc0 : (clampOdeUnitIcc 0 : ℝ) = 0 := by
        rw [clampOdeUnitIcc_eq_of_mem ⟨by norm_num, by norm_num⟩]
      rw [hc0, intervalIntegral.integral_same, smul_zero, sub_zero] at h0
      exact sub_eq_zero.mp h0
    exact h0_eq.trans hT1_0
  · intro t ht x hx
    have hT1_OP : (T₁, x) ∈ O_P := (hρ_sub (hbox_ball (by rw [abs_of_pos hT₁_pos]) hx)).1.1
    have hT1_eq : Φ ((T₁, x), Ψ (T₁, x)) = 0 := (hΨ_spec (T₁, x) hT1_OP).2
    let g_int : ℝ → E := fun u => F_χ (Ψ (T₁, x) (clampOdeUnitIcc u))
    have hg_cont : Continuous g_int :=
      hFχ_sm.continuous.comp ((Ψ (T₁, x)).continuous.comp continuous_clampOdeUnitIcc)
    let G_fn : ℝ → E := fun s => x + T₁ • ∫ u in (0 : ℝ)..(s / T₁), g_int u
    have hev_eq : (fun s => ϕ s x) =ᶠ[𝓝 t] G_fn := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [(hrescale s hs x hx).1]
      have hs_mem : s / T₁ ∈ Set.Icc (-1 : ℝ) 1 := by
        refine Set.mem_Icc.mpr (abs_le.mp ?_)
        rw [abs_div, abs_of_pos hT₁_pos]
        exact (div_le_one hT₁_pos).mpr (abs_lt.mpr hs).le
      have h0 : Φ ((T₁, x), Ψ (T₁, x)) (clampOdeUnitIcc (s / T₁)) = 0 := by
        rw [hT1_eq]; rfl
      change Ψ (T₁, x) (clampOdeUnitIcc (s / T₁)) - x -
        T₁ • (∫ τ in (0 : ℝ)..(clampOdeUnitIcc (s / T₁) : ℝ),
          F_χ (Ψ (T₁, x) (clampOdeUnitIcc τ))) = 0 at h0
      have hcs : (clampOdeUnitIcc (s / T₁) : ℝ) = s / T₁ := by
        rw [clampOdeUnitIcc_eq_of_mem hs_mem]
      rw [hcs] at h0
      exact sub_eq_zero.mp (by simpa [G_fn, g_int, sub_sub] using h0)
    have hd_prim : HasDerivAt (fun w => ∫ u in (0 : ℝ)..w, g_int u) (g_int (t / T₁)) (t / T₁) :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 (t / T₁))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (t / T₁)))
        hg_cont.continuousAt
    have hd_comp : HasDerivAt (fun s => ∫ u in (0 : ℝ)..(s / T₁), g_int u)
        (T₁⁻¹ • g_int (t / T₁)) t := by
      have hdiv : HasDerivAt (fun s : ℝ => s / T₁) (T₁⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (T₁⁻¹)
      exact hd_prim.scomp t hdiv
    have hd_G : HasDerivAt G_fn (g_int (t / T₁)) t := by
      have h1 := ((hasDerivAt_const t x).add (hd_comp.const_smul T₁))
      have hcancel : (0 : E) + T₁ • (T₁⁻¹ • g_int (t / T₁)) = g_int (t / T₁) := by
        rw [zero_add, smul_smul, mul_inv_cancel₀ hT₁_pos.ne', one_smul]
      rwa [hcancel] at h1
    have hg_val : g_int (t / T₁) = F (ϕ t x) := by
      dsimp [g_int]
      rw [← (hrescale t ht x hx).1]
      exact hFχ_eq (ϕ t x) (mem_closedBall_iff_norm.mpr (hrescale t ht x hx).2.le)
    rw [hg_val] at hd_G
    exact hd_G.congr_of_eventuallyEq hev_eq

/-- **Global Autonomous ODE Uniqueness on Any Open Interval `Ioo a b` (`0 sorry`)**:
Any two trajectories `γ₁, γ₂ : ℝ → E` in an open set `Ω_E` of a `C¹` vector field `F` that agree
at `t₀ ∈ Ioo a b` agree on all of `Ioo a b`. -/
theorem ode_solution_unique_on_Ioo {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω_E : Set E} (hOpen : IsOpen Ω_E) {F : E → E} (hF : ContDiffOn ℝ 1 F Ω_E)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ∀ t ∈ Ioo a b, γ₁ t ∈ Ω_E ∧ HasDerivAt γ₁ (F (γ₁ t)) t)
    (hγ₂ : ∀ t ∈ Ioo a b, γ₂ t ∈ Ω_E ∧ HasDerivAt γ₂ (F (γ₂ t)) t)
    (h0 : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hab : a < b := lt_trans ht₀.1 ht₀.2
  have : PreconnectedSpace (Ioo a b) :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_Ioo hab).isPreconnected
  let S : Set (Ioo a b) := {s | γ₁ (s : ℝ) = γ₂ (s : ℝ)}
  have hc₁ : Continuous (fun s : Ioo a b => γ₁ (s : ℝ)) :=
    continuous_iff_continuousAt.mpr fun s =>
      ((hγ₁ s.1 s.2).2.continuousAt).comp continuous_subtype_val.continuousAt
  have hc₂ : Continuous (fun s : Ioo a b => γ₂ (s : ℝ)) :=
    continuous_iff_continuousAt.mpr fun s =>
      ((hγ₂ s.1 s.2).2.continuousAt).comp continuous_subtype_val.continuousAt
  have hClosed : IsClosed S := isClosed_eq hc₁ hc₂
  have hOpenS : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s₁ hs₁
    let x₁ : E := γ₁ (s₁ : ℝ)
    have hx₁ : x₁ ∈ Ω_E := (hγ₁ s₁.1 s₁.2).1
    rcases Metric.isOpen_iff.mp hOpen x₁ hx₁ with ⟨R₀, hR₀, hball_R₀⟩
    let r : ℝ := R₀ / 2
    have hr_pos : 0 < r := half_pos hR₀
    have hcball_sub : closedBall x₁ r ⊆ Ω_E :=
      Subset.trans (closedBall_subset_ball (half_lt_self hR₀)) hball_R₀
    -- F is Lipschitz on the compact convex ball closedBall x₁ r
    have hdf_cont : ContinuousOn (fun x => ‖fderiv ℝ F x‖) (closedBall x₁ r) := by
      have hc_fd : ContinuousOn (fderiv ℝ F) Ω_E := hF.continuousOn_fderiv_of_isOpen hOpen le_rfl
      exact continuous_norm.comp_continuousOn (hc_fd.mono hcball_sub)
    obtain ⟨C_lip, hC_lip⟩ : ∃ C : ℝ≥0, ∀ x ∈ closedBall x₁ r, ‖fderiv ℝ F x‖₊ ≤ C := by
      rcases (isCompact_closedBall x₁ r).exists_bound_of_continuousOn hdf_cont with ⟨M, hM⟩
      refine ⟨Real.toNNReal (max M 0), fun x hx => ?_⟩
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right M 0)]
      have hMx : ‖‖fderiv ℝ F x‖‖ ≤ M := hM x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hMx
      exact le_trans hMx (le_max_left M 0)
    have hLip : LipschitzOnWith C_lip F (closedBall x₁ r) :=
      Convex.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x hx => (hF.contDiffAt (hOpen.mem_nhds (hcball_sub hx))).differentiableAt one_ne_zero)
        hC_lip (convex_closedBall x₁ r)
    -- Choose δ > 0 so Ioo (s₁ - δ, s₁ + δ) ⊆ Ioo a b and γ₁, γ₂ stay in closedBall x₁ r
    have hγ₁_at : ContinuousAt γ₁ (s₁ : ℝ) := (hγ₁ s₁.1 s₁.2).2.continuousAt
    have hγ₂_at : ContinuousAt γ₂ (s₁ : ℝ) := (hγ₂ s₁.1 s₁.2).2.continuousAt
    have hγ₂_x₁ : γ₂ (s₁ : ℝ) = x₁ := hs₁.symm
    have hnhds : Ioo a b ∩ γ₁ ⁻¹' ball x₁ r ∩ γ₂ ⁻¹' ball x₁ r ∈ 𝓝 (s₁ : ℝ) :=
      Filter.inter_mem
        (Filter.inter_mem (Ioo_mem_nhds s₁.2.1 s₁.2.2)
          (hγ₁_at.preimage_mem_nhds (Metric.ball_mem_nhds x₁ hr_pos)))
        (hγ₂_at.preimage_mem_nhds (by rw [hγ₂_x₁]; exact Metric.ball_mem_nhds x₁ hr_pos))
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun s hs_dist => ?_⟩
    have hs_Ioo : (s : ℝ) ∈ Ioo ((s₁ : ℝ) - δ) ((s₁ : ℝ) + δ) := by
      have hd : |(s : ℝ) - (s₁ : ℝ)| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hs_dist
      rcases abs_lt.mp hd with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hs₁_in : (s₁ : ℝ) ∈ Ioo ((s₁ : ℝ) - δ) ((s₁ : ℝ) + δ) :=
      ⟨by linarith, by linarith⟩
    have hsub_δ : Ioo ((s₁ : ℝ) - δ) ((s₁ : ℝ) + δ) ⊆
        Ioo a b ∩ γ₁ ⁻¹' ball x₁ r ∩ γ₂ ⁻¹' ball x₁ r := by
      intro τ hτ
      refine hδ_sub ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have heq_loc := ODE_solution_unique_of_mem_Ioo
      (v := fun _ => F) (s := fun _ => closedBall x₁ r) (K := C_lip)
      (a := (s₁ : ℝ) - δ) (b := (s₁ : ℝ) + δ) (t₀ := (s₁ : ℝ))
      (fun _ _ => hLip)
      hs₁_in
      (fun τ hτ => ⟨(hγ₁ τ (hsub_δ hτ).1.1).2,
        ball_subset_closedBall (hsub_δ hτ).1.2⟩)
      (fun τ hτ => ⟨(hγ₂ τ (hsub_δ hτ).1.1).2,
        ball_subset_closedBall (hsub_δ hτ).2⟩)
      hs₁
    exact heq_loc hs_Ioo
  have hClopen : IsClopen S := ⟨hClosed, hOpenS⟩
  rcases isClopen_iff.mp hClopen with hEmpty | hUniv
  · exfalso
    have hmem : (⟨t₀, ht₀⟩ : Ioo a b) ∈ S := h0
    rw [hEmpty] at hmem
    exact hmem
  · intro t ht
    have hmem : (⟨t, ht⟩ : Ioo a b) ∈ S := by rw [hUniv]; trivial
    exact hmem

/-- **Uniform `C^∞` Local ODE Flow on an Open Neighborhood of Any Compact Set `K ⊆ Ω_E` (`0 sorry`)**:
Given an open set `Ω_E ⊆ E`, a compact subset `K ⊆ Ω_E`, and a `C^∞` vector field `F` on `Ω_E`,
there exist `ε > 0`, an open neighborhood `W` (`K ⊆ W ⊆ Ω_E`), and a smooth local flow
`Φ : ℝ → E → E` on `Ioo (-ε) ε ×ˢ W` satisfying `(d/dt) Φ(t, x) = F(Φ(t, x))`, `Φ(0, x) = x`,
and the autonomous local group law `Φ (t + s) x = Φ t (Φ s x)`. -/
theorem exists_contDiffOn_ode_flow_on_compact {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω_E K : Set E} (hOpen : IsOpen Ω_E) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω_E)
    {F : E → E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω_E) :
    ∃ (ε : ℝ) (W : Set E) (Φ : ℝ → E → E),
      0 < ε ∧
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω_E ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (Ioo (-ε) ε ×ˢ W) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, Φ t x ∈ Ω_E) ∧
      (∀ x ∈ W, Φ 0 x = x) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      (∀ t s : ℝ, ∀ x ∈ W,
        s ∈ Ioo (-ε) ε → t ∈ Ioo (-ε) ε → t + s ∈ Ioo (-ε) ε → Φ s x ∈ W →
        Φ (t + s) x = Φ t (Φ s x)) := by
  classical
  have hF1 : ContDiffOn ℝ 1 F Ω_E := hF.of_le (by simp)
  by_cases hKne : K.Nonempty
  · have hpoint : ∀ x : K,
        ∃ (ε δ : ℝ) (ϕ : ℝ → E → E),
          0 < ε ∧ 0 < δ ∧ ball (x : E) δ ⊆ Ω_E ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ϕ) (Ioo (-ε) ε ×ˢ ball (x : E) δ) ∧
          (∀ t ∈ Ioo (-ε) ε, ∀ y ∈ ball (x : E) δ, ϕ t y ∈ Ω_E) ∧
          (∀ y ∈ ball (x : E) δ, ϕ 0 y = y) ∧
          (∀ t ∈ Ioo (-ε) ε, ∀ y ∈ ball (x : E) δ, HasDerivAt (fun s => ϕ s y) (F (ϕ t y)) t) :=
      fun x => exists_contDiffOn_ode_flow_nhds hOpen hF (hK_sub x.2)
    choose ε_f δ_f ϕ_f hε_pos hδ_pos hball_sub hϕ_sm hϕ_mem hϕ_zero hϕ_ode using hpoint
    have hcover : K ⊆ ⋃ i : K, ball (i : E) (δ_f i) := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
    rcases hK_comp.elim_finite_subcover (fun i : K => ball (i : E) (δ_f i))
      (fun _ => isOpen_ball) hcover with ⟨F_idx, hF_cover⟩
    rcases hKne with ⟨x_k, hx_k⟩
    rcases mem_iUnion₂.mp (hF_cover hx_k) with ⟨i₀, hi₀_F, _⟩
    have hF_ne : F_idx.Nonempty := ⟨i₀, hi₀_F⟩
    let ε : ℝ := F_idx.inf' hF_ne ε_f
    have hε : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun i _ => hε_pos i
    have hε_le : ∀ i ∈ F_idx, ε ≤ ε_f i := fun i hi => Finset.inf'_le ε_f hi
    let W : Set E := ⋃ i ∈ F_idx, ball (i : E) (δ_f i)
    have hOpenW : IsOpen W := isOpen_biUnion fun _ _ => isOpen_ball
    have hW_sub : W ⊆ Ω_E := iUnion₂_subset fun i _ => hball_sub i
    let Φ : ℝ → E → E := fun t y =>
      if hy : ∃ i ∈ F_idx, y ∈ ball (i : E) (δ_f i) then
        ϕ_f (Classical.choose hy) t y
      else y
    -- On each member ball (i, δ_f i) (i ∈ F_idx), Φ agrees identically with ϕ_f i on Ioo (-ε) ε
    have hΦ_agrees : ∀ i ∈ F_idx, ∀ t ∈ Ioo (-ε) ε, ∀ y ∈ ball (i : E) (δ_f i),
        Φ t y = ϕ_f i t y := by
      intro i hi t ht y hy_i
      have hex : ∃ j ∈ F_idx, y ∈ ball (j : E) (δ_f j) := ⟨i, hi, hy_i⟩
      dsimp [Φ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      let j := Classical.choose hex
      rcases Classical.choose_spec hex with ⟨hj_F, hy_j⟩
      have hsub_i : Ioo (-ε) ε ⊆ Ioo (-ε_f i) (ε_f i) := fun τ hτ =>
        ⟨by linarith [hτ.1, hε_le i hi], by linarith [hτ.2, hε_le i hi]⟩
      have hsub_j : Ioo (-ε) ε ⊆ Ioo (-ε_f j) (ε_f j) := fun τ hτ =>
        ⟨by linarith [hτ.1, hε_le j hj_F], by linarith [hτ.2, hε_le j hj_F]⟩
      have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
      exact ode_solution_unique_on_Ioo hOpen hF1 h0_mem
        (fun τ hτ => ⟨hϕ_mem j τ (hsub_j hτ) y hy_j, hϕ_ode j τ (hsub_j hτ) y hy_j⟩)
        (fun τ hτ => ⟨hϕ_mem i τ (hsub_i hτ) y hy_i, hϕ_ode i τ (hsub_i hτ) y hy_i⟩)
        ((hϕ_zero j y hy_j).trans (hϕ_zero i y hy_i).symm)
        ht
    have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (Ioo (-ε) ε ×ˢ W) := by
      intro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
      rcases mem_iUnion₂.mp hy₀ with ⟨i, hi, hy₀_i⟩
      let U_i : Set (ℝ × E) := Ioo (-ε) ε ×ˢ ball (i : E) (δ_f i)
      have hOpen_Ui : IsOpen U_i := isOpen_Ioo.prod isOpen_ball
      have hp_Ui : (t₀, y₀) ∈ U_i := ⟨ht₀, hy₀_i⟩
      have hsub_Ui : U_i ⊆ Ioo (-ε_f i) (ε_f i) ×ˢ ball (i : E) (δ_f i) := fun ⟨τ, y⟩ ⟨hτ, hy⟩ =>
        ⟨⟨by linarith [hτ.1, hε_le i hi], by linarith [hτ.2, hε_le i hi]⟩, hy⟩
      have hϕi_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (ϕ_f i)) (t₀, y₀) :=
        ((hϕ_sm i).mono hsub_Ui).contDiffAt (hOpen_Ui.mem_nhds hp_Ui)
      have hev : Function.uncurry Φ =ᶠ[𝓝 (t₀, y₀)] Function.uncurry (ϕ_f i) := by
        filter_upwards [hOpen_Ui.mem_nhds hp_Ui] with ⟨τ, y⟩ ⟨hτ, hy⟩
        exact hΦ_agrees i hi τ hτ y hy
      exact (hϕi_at.congr_of_eventuallyEq hev).contDiffWithinAt
    have hΦ_mem : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, Φ t x ∈ Ω_E := by
      intro t ht x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx_i⟩
      rw [hΦ_agrees i hi t ht x hx_i]
      exact hϕ_mem i t ⟨by linarith [ht.1, hε_le i hi], by linarith [ht.2, hε_le i hi]⟩ x hx_i
    have hΦ_zero : ∀ x ∈ W, Φ 0 x = x := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx_i⟩
      rw [hΦ_agrees i hi 0 ⟨by linarith, hε⟩ x hx_i]
      exact hϕ_zero i x hx_i
    have hΦ_ode : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t := by
      intro t ht x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx_i⟩
      have hev : (fun s => Φ s x) =ᶠ[𝓝 t] (fun s => ϕ_f i s x) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hΦ_agrees i hi s hs x hx_i
      rw [hΦ_agrees i hi t ht x hx_i]
      exact (hϕ_ode i t ⟨by linarith [ht.1, hε_le i hi], by linarith [ht.2, hε_le i hi]⟩ x hx_i)
        |>.congr_of_eventuallyEq hev
    refine ⟨ε, W, Φ, hε, hOpenW, hF_cover, hW_sub, hΦ_sm, hΦ_mem, hΦ_zero, hΦ_ode, ?_⟩
    intro t s x hx hs ht hts hΦsx
    let a : ℝ := max (-ε) (-ε - s)
    let b : ℝ := min ε (ε - s)
    have h0_ab : (0 : ℝ) ∈ Ioo a b := by
      refine ⟨max_lt (by linarith) (by linarith [hs.1]), lt_min hε (by linarith [hs.2])⟩
    have ht_ab : t ∈ Ioo a b := by
      refine ⟨max_lt ht.1 (by linarith [hts.1]), lt_min ht.2 (by linarith [hts.2])⟩
    have h_eq := ode_solution_unique_on_Ioo hOpen hF1 h0_ab
      (γ₁ := fun τ => Φ (τ + s) x) (γ₂ := fun τ => Φ τ (Φ s x))
      (fun τ hτ => by
        have hτs : τ + s ∈ Ioo (-ε) ε :=
          ⟨by linarith [(max_lt_iff.mp hτ.1).2], by linarith [(lt_min_iff.mp hτ.2).2]⟩
        refine ⟨hΦ_mem (τ + s) hτs x hx, ?_⟩
        have hc := (hΦ_ode (τ + s) hτs x hx).scomp τ ((hasDerivAt_id τ).add_const s)
        rw [one_smul] at hc
        exact hc)
      (fun τ hτ => by
        have hτ_in : τ ∈ Ioo (-ε) ε :=
          ⟨(max_lt_iff.mp hτ.1).1, (lt_min_iff.mp hτ.2).1⟩
        exact ⟨hΦ_mem τ hτ_in (Φ s x) hΦsx, hΦ_ode τ hτ_in (Φ s x) hΦsx⟩)
      (by rw [zero_add, hΦ_zero (Φ s x) hΦsx])
    exact h_eq ht_ab
  · have hK_eq : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst hK_eq
    refine ⟨1, ∅, fun _ x => x, zero_lt_one, isOpen_empty, Subset.rfl, empty_subset _,
      fun _ hp => False.elim hp.2, fun _ _ _ hx => False.elim hx,
      fun _ hx => False.elim hx, fun _ _ _ hx => False.elim hx,
      fun _ _ _ hx => False.elim hx⟩

/-- **Complete Global `C^∞` ODE Flow on an Open Invariant Set Inside a Compact Set (`0 sorry`)**:
If `U_inv ⊆ K ⊆ Ω_E` (`IsOpen U_inv`, `IsCompact K`) and every local trajectory starting in `U_inv`
stays inside `U_inv` (for instance, an open spherical shell `{r₁ < ‖x‖ < r₂}` for a vector field
satisfying `⟨x, F x⟩ = 0`), then `F` generates a complete global `C^∞` flow `Φ : ℝ → E → E` on
`univ ×ˢ U_inv` satisfying `Φ(0, x) = x`, `(d/dt) Φ(t, x) = F(Φ(t, x))`, `Φ(t, x) ∈ U_inv`, and
the global group law `Φ (t + s) x = Φ t (Φ s x)` for all `t, s ∈ ℝ` and `x ∈ U_inv`. -/
theorem exists_global_contDiffOn_ode_flow_on_open_invariant {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω_E K U_inv : Set E} (hOpen : IsOpen Ω_E) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω_E)
    (hOpen_U : IsOpen U_inv) (hU_sub_K : U_inv ⊆ K)
    {F : E → E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω_E)
    (hInv : ∀ {a b : ℝ} {γ : ℝ → E}, (0 : ℝ) ∈ Ioo a b → γ 0 ∈ U_inv →
      (∀ t ∈ Ioo a b, γ t ∈ Ω_E ∧ HasDerivAt γ (F (γ t)) t) →
      ∀ t ∈ Ioo a b, γ t ∈ U_inv) :
    ∃ Φ : ℝ → E → E,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U_inv) ∧
      (∀ t : ℝ, ∀ x ∈ U_inv, Φ t x ∈ U_inv) ∧
      (∀ x ∈ U_inv, Φ 0 x = x) ∧
      (∀ t : ℝ, ∀ x ∈ U_inv, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      (∀ t s : ℝ, ∀ x ∈ U_inv, Φ (t + s) x = Φ t (Φ s x)) := by
  have hF1 : ContDiffOn ℝ 1 F Ω_E := hF.of_le (by simp)
  rcases exists_contDiffOn_ode_flow_on_compact hOpen hK_comp hK_sub hF with
    ⟨ε, W, Φ_loc, hε, _, hK_W, hW_Ω, hΦloc_sm, hΦloc_mem, hΦloc_zero, hΦloc_ode, hΦloc_grp⟩
  have hU_W : U_inv ⊆ W := Subset.trans hU_sub_K hK_W
  have hΦloc_U : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U_inv, Φ_loc t x ∈ U_inv := by
    intro t ht x hx
    exact hInv ⟨by linarith, hε⟩ (by rw [hΦloc_zero x (hU_W hx)]; exact hx)
      (fun τ hτ => ⟨hΦloc_mem τ hτ x (hU_W hx), hΦloc_ode τ hτ x (hU_W hx)⟩) t ht
  let h : ℝ := ε / 2
  have hh_pos : 0 < h := half_pos hε
  -- N-step equal-subdivision iterate Ψ_iter N t x = (Φ_loc (t / N))^[N] x
  let iterStep : ℕ → ℝ → E → E := fun N δ x => Nat.iterate (Φ_loc δ) N x
  have hiter_U : ∀ (N : ℕ) {δ : ℝ}, δ ∈ Ioo (-ε) ε → ∀ x ∈ U_inv, iterStep N δ x ∈ U_inv := by
    intro N
    induction N with
    | zero => intro _ _ x hx; exact hx
    | succ N ih =>
        intro δ hδ x hx
        change iterStep N δ (Φ_loc δ x) ∈ U_inv
        exact ih hδ (Φ_loc δ x) (hΦloc_U δ hδ x hx)
  have hiter_sm : ∀ N : ℕ,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (iterStep N)) (Ioo (-ε) ε ×ˢ U_inv) := by
    intro N
    induction N with
    | zero =>
        exact contDiff_snd.contDiffOn
    | succ N ih =>
        have hstep1 : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × E => (p.1, Φ_loc p.1 p.2)) (Ioo (-ε) ε ×ˢ U_inv) :=
          contDiff_fst.contDiffOn.prodMk (hΦloc_sm.mono (prod_mono Subset.rfl hU_W))
        exact ih.comp hstep1 fun ⟨δ, x⟩ ⟨hδ, hx⟩ => ⟨hδ, hΦloc_U δ hδ x hx⟩
  -- Commutation of Φ_loc a and Φ_loc b on U_inv for a, b ∈ Ioo (-h) h
  have hcomm : ∀ {a b : ℝ}, a ∈ Ioo (-h) h → b ∈ Ioo (-h) h → ∀ x ∈ U_inv,
      Φ_loc a (Φ_loc b x) = Φ_loc b (Φ_loc a x) := by
    intro a b ha hb x hx
    have ha_ε : a ∈ Ioo (-ε) ε := ⟨by dsimp [h] at ha; linarith [ha.1], by dsimp [h] at ha; linarith [ha.2]⟩
    have hb_ε : b ∈ Ioo (-ε) ε := ⟨by dsimp [h] at hb; linarith [hb.1], by dsimp [h] at hb; linarith [hb.2]⟩
    have hab_ε : a + b ∈ Ioo (-ε) ε :=
      ⟨by dsimp [h] at ha hb; linarith [ha.1, hb.1], by dsimp [h] at ha hb; linarith [ha.2, hb.2]⟩
    have hba_ε : b + a ∈ Ioo (-ε) ε := by rwa [add_comm]
    rw [← hΦloc_grp a b x (hU_W hx) hb_ε ha_ε hab_ε (hU_W (hΦloc_U b hb_ε x hx)),
        ← hΦloc_grp b a x (hU_W hx) ha_ε hb_ε hba_ε (hU_W (hΦloc_U a ha_ε x hx)),
        add_comm]
  have hcomm_iter : ∀ (N : ℕ) {a b : ℝ}, a ∈ Ioo (-h) h → b ∈ Ioo (-h) h → ∀ x ∈ U_inv,
      Φ_loc a (iterStep N b x) = iterStep N b (Φ_loc a x) := by
    intro N
    induction N with
    | zero => intro _ _ _ _ x _; rfl
    | succ N ih =>
        intro a b ha hb x hx
        have hb_ε : b ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at hb; linarith [hb.1], by dsimp [h] at hb; linarith [hb.2]⟩
        change Φ_loc a (iterStep N b (Φ_loc b x)) = iterStep N b (Φ_loc b (Φ_loc a x))
        rw [ih ha hb (Φ_loc b x) (hΦloc_U b hb_ε x hx), hcomm ha hb x hx]
  have hiter_add : ∀ (N : ℕ) {a b : ℝ}, a ∈ Ioo (-h) h → b ∈ Ioo (-h) h → ∀ x ∈ U_inv,
      iterStep N (a + b) x = iterStep N a (iterStep N b x) := by
    intro N
    induction N with
    | zero => intro _ _ _ _ x _; rfl
    | succ N ih =>
        intro a b ha hb x hx
        have ha_ε : a ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at ha; linarith [ha.1], by dsimp [h] at ha; linarith [ha.2]⟩
        have hb_ε : b ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at hb; linarith [hb.1], by dsimp [h] at hb; linarith [hb.2]⟩
        have hab_ε : a + b ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at ha hb; linarith [ha.1, hb.1], by dsimp [h] at ha hb; linarith [ha.2, hb.2]⟩
        change iterStep N (a + b) (Φ_loc (a + b) x) =
          iterStep N a (Φ_loc a (iterStep N b (Φ_loc b x)))
        rw [hΦloc_grp a b x (hU_W hx) hb_ε ha_ε hab_ε (hU_W (hΦloc_U b hb_ε x hx)),
            ih ha hb (Φ_loc a (Φ_loc b x)) (hΦloc_U a ha_ε _ (hΦloc_U b hb_ε x hx)),
            hcomm_iter N ha hb (Φ_loc b x) (hΦloc_U b hb_ε x hx)]
  have hiter_mul : ∀ (N : ℕ) {δ : ℝ},
      (∀ k : ℕ, k ≤ N → (k : ℝ) * δ ∈ Ioo (-ε) ε) → δ ∈ Ioo (-ε) ε →
      ∀ x ∈ U_inv, iterStep N δ x = Φ_loc ((N : ℝ) * δ) x := by
    intro N
    induction N with
    | zero =>
        intro δ _ _ x hx
        simp [iterStep, hΦloc_zero x (hU_W hx)]
    | succ N ih =>
        intro δ hk hδ x hx
        have hkN : ∀ k : ℕ, k ≤ N → (k : ℝ) * δ ∈ Ioo (-ε) ε :=
          fun k hle => hk k (Nat.le_succ_of_le hle)
        have hNδ_in : (N : ℝ) * δ ∈ Ioo (-ε) ε := hkN N le_rfl
        have hadd_eq : (N : ℝ) * δ + δ = ((N + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        have hstep_comm : iterStep N δ (Φ_loc δ x) = Φ_loc δ (iterStep N δ x) :=
          Function.iterate_succ_apply' (Φ_loc δ) N x
        change iterStep N δ (Φ_loc δ x) = Φ_loc (((N + 1 : ℕ) : ℝ) * δ) x
        rw [hstep_comm, ih hkN hδ x hx, ← hadd_eq, add_comm ((N : ℝ) * δ) δ]
        exact (hΦloc_grp δ ((N : ℝ) * δ) x (hU_W hx) hNδ_in hδ
          (by rw [add_comm, hadd_eq]; exact hk (N + 1) le_rfl)
          (hU_W (hΦloc_U ((N : ℝ) * δ) hNδ_in x hx))).symm
  -- Define Ψ_N(t, x) := iterStep N (t / N) x for N ≥ 1
  let Ψ_N : ℕ → ℝ → E → E := fun N t x => iterStep N (t / (N : ℝ)) x
  have hΨN_props : ∀ {N : ℕ} (hN : 1 ≤ N),
      let R := (N : ℝ) * h
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (Ψ_N N)) (Ioo (-R) R ×ˢ U_inv) ∧
      (∀ t ∈ Ioo (-R) R, ∀ x ∈ U_inv, Ψ_N N t x ∈ U_inv) ∧
      (∀ x ∈ U_inv, Ψ_N N 0 x = x) ∧
      (∀ t ∈ Ioo (-R) R, ∀ x ∈ U_inv, HasDerivAt (fun s => Ψ_N N s x) (F (Ψ_N N t x)) t) := by
    intro N hN R
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hdiv_in_h : ∀ {t : ℝ}, t ∈ Ioo (-R) R → t / (N : ℝ) ∈ Ioo (-h) h := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hN_pos]; dsimp [R] at ht; linarith [ht.1]
      · rw [div_lt_iff₀ hN_pos]; dsimp [R] at ht; linarith [ht.2]
    have hdiv_in_ε : ∀ {t : ℝ}, t ∈ Ioo (-R) R → t / (N : ℝ) ∈ Ioo (-ε) ε := by
      intro t ht
      have hh_in := hdiv_in_h ht
      exact ⟨by dsimp [h] at hh_in; linarith [hh_in.1], by dsimp [h] at hh_in; linarith [hh_in.2]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (p.1 / (N : ℝ), p.2))
          (Ioo (-R) R ×ˢ U_inv) :=
        (contDiff_fst.div_const (N : ℝ)).contDiffOn.prodMk contDiff_snd.contDiffOn
      exact (hiter_sm N).comp hmap fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨hdiv_in_ε ht, hx⟩
    · intro t ht x hx
      exact hiter_U N (hdiv_in_ε ht) x hx
    · intro x hx
      dsimp [Ψ_N]
      rw [zero_div]
      clear hN hN_pos R hdiv_in_h hdiv_in_ε
      induction N with
      | zero => rfl
      | succ M ih =>
          change iterStep M 0 (Φ_loc 0 x) = x
          rw [hΦloc_zero x (hU_W hx), ih]
    · intro t₀ ht₀ x hx
      have ht₀_h : t₀ / (N : ℝ) ∈ Ioo (-h) h := hdiv_in_h ht₀
      have hev_loc : (fun s => Ψ_N N s x) =ᶠ[𝓝 t₀] (fun s => Φ_loc (s - t₀) (Ψ_N N t₀ x)) := by
        filter_upwards [Ioo_mem_nhds (a := t₀ - h) (b := t₀ + h) (by linarith) (by linarith)]
          with s hs
        let τ : ℝ := s - t₀
        have hτ_h : τ ∈ Ioo (-h) h := ⟨by dsimp [τ]; linarith [hs.1], by dsimp [τ]; linarith [hs.2]⟩
        have hτN_h : τ / (N : ℝ) ∈ Ioo (-h) h := by
          have h1le : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          refine abs_lt.mp ?_
          rw [abs_div, abs_of_pos hN_pos]
          exact lt_of_le_of_lt (div_le_self (abs_nonneg τ) h1le) (abs_lt.mpr hτ_h)
        have hsplit : s / (N : ℝ) = τ / (N : ℝ) + t₀ / (N : ℝ) := by
          dsimp [τ]; ring
        dsimp [Ψ_N]
        rw [hsplit, hiter_add N hτN_h ht₀_h x hx]
        have hk_bound : ∀ k : ℕ, k ≤ N → (k : ℝ) * (τ / (N : ℝ)) ∈ Ioo (-ε) ε := by
          intro k hkle
          have hk_leN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkle
          have habs : |(k : ℝ) * (τ / (N : ℝ))| < ε := by
            rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hN_pos]
            calc (k : ℝ) * (|τ| / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) * |τ| := by ring
              _ ≤ 1 * |τ| := mul_le_mul_of_nonneg_right
                  ((div_le_one hN_pos).mpr hk_leN) (abs_nonneg τ)
              _ = |τ| := one_mul _
              _ < h := abs_lt.mpr hτ_h
              _ < ε := half_lt_self hε
          exact abs_lt.mp habs
        have hτN_ε : τ / (N : ℝ) ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at hτN_h; linarith [hτN_h.1], by dsimp [h] at hτN_h; linarith [hτN_h.2]⟩
        rw [hiter_mul N hk_bound hτN_ε (iterStep N (t₀ / (N : ℝ)) x)
          (hiter_U N (hdiv_in_ε ht₀) x hx)]
        have hmul_cancel : (N : ℝ) * (τ / (N : ℝ)) = s - t₀ := by
          dsimp [τ]; exact mul_div_cancel₀ _ hN_pos.ne'
        rw [hmul_cancel]
      have hd0 : HasDerivAt (fun s => Φ_loc (s - t₀) (Ψ_N N t₀ x))
          (F (Φ_loc 0 (Ψ_N N t₀ x))) t₀ := by
        have h0_ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
        have hd_loc := hΦloc_ode 0 h0_ε (Ψ_N N t₀ x)
          (hU_W (hiter_U N (hdiv_in_ε ht₀) x hx))
        let g_sh : ℝ → ℝ := fun s => s - t₀
        have hg_t0 : g_sh t₀ = 0 := sub_self t₀
        have hd_loc' : HasDerivAt (fun u => Φ_loc u (Ψ_N N t₀ x))
            (F (Φ_loc 0 (Ψ_N N t₀ x))) (g_sh t₀) := by
          rwa [hg_t0]
        have hsub_d : HasDerivAt g_sh 1 t₀ :=
          (hasDerivAt_id t₀).sub_const t₀
        have hc := hd_loc'.scomp t₀ hsub_d
        rw [one_smul] at hc
        exact hc
      rw [hΦloc_zero (Ψ_N N t₀ x) (hU_W (hiter_U N (hdiv_in_ε ht₀) x hx))] at hd0
      exact hd0.congr_of_eventuallyEq hev_loc
  -- Pairwise agreement of Ψ_N and Ψ_M on their common domain
  have hΨN_agree : ∀ {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {t : ℝ},
      t ∈ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h) →
      t ∈ Ioo (-((M : ℝ) * h)) ((M : ℝ) * h) →
      ∀ x ∈ U_inv, Ψ_N N t x = Ψ_N M t x := by
    intro N M hN hM t htN htM x hx
    let R_min : ℝ := min ((N : ℝ) * h) ((M : ℝ) * h)
    have hR_pos : 0 < R_min := lt_min
      (mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) hh_pos)
      (mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)) hh_pos)
    have h0_R : (0 : ℝ) ∈ Ioo (-R_min) R_min := ⟨by linarith, hR_pos⟩
    have ht_R : t ∈ Ioo (-R_min) R_min := by
      refine ⟨?_, lt_min htN.2 htM.2⟩
      dsimp [R_min]
      rcases min_cases ((N : ℝ) * h) ((M : ℝ) * h) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · exact htN.1
      · exact htM.1
    have hN_sub : Ioo (-R_min) R_min ⊆ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h) := fun τ hτ =>
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hM_sub : Ioo (-R_min) R_min ⊆ Ioo (-((M : ℝ) * h)) ((M : ℝ) * h) := fun τ hτ =>
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
    exact ode_solution_unique_on_Ioo hOpen hF1 h0_R
      (fun τ hτ => ⟨hW_Ω (hU_W ((hΨN_props hN).2.1 τ (hN_sub hτ) x hx)),
        (hΨN_props hN).2.2.2 τ (hN_sub hτ) x hx⟩)
      (fun τ hτ => ⟨hW_Ω (hU_W ((hΨN_props hM).2.1 τ (hM_sub hτ) x hx)),
        (hΨN_props hM).2.2.2 τ (hM_sub hτ) x hx⟩)
      (((hΨN_props hN).2.2.1 x hx).trans ((hΨN_props hM).2.2.1 x hx).symm)
      ht_R
  -- Assemble the global flow Φ(t, x) := Ψ_N (Nat.floor (|t| / h) + 2) t x
  let N_of : ℝ → ℕ := fun t => Nat.floor (|t| / h) + 2
  have hN_of_ge : ∀ t : ℝ, 1 ≤ N_of t := fun _ => by dsimp [N_of]; omega
  have ht_in_Nof : ∀ t : ℝ, t ∈ Ioo (-((N_of t : ℝ) * h)) ((N_of t : ℝ) * h) := by
    intro t
    have hlt : |t| / h < (N_of t : ℝ) := by
      dsimp [N_of]
      push_cast
      have hf := Nat.lt_floor_add_one (|t| / h)
      linarith
    have habs : |t| < (N_of t : ℝ) * h := (div_lt_iff₀ hh_pos).mp hlt
    exact abs_lt.mp habs
  let Φ : ℝ → E → E := fun t x => Ψ_N (N_of t) t x
  have hΦ_eq_ΨN : ∀ {N : ℕ} (hN : 1 ≤ N), ∀ t ∈ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h),
      ∀ x ∈ U_inv, Φ t x = Ψ_N N t x :=
    fun hN t ht x hx => hΨN_agree (hN_of_ge t) hN (ht_in_Nof t) ht x hx
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U_inv) := by
    intro ⟨t₀, x₀⟩ ⟨_, hx₀⟩
    let N := N_of t₀
    have hN : 1 ≤ N := hN_of_ge t₀
    let R := (N : ℝ) * h
    have ht₀_R : t₀ ∈ Ioo (-R) R := ht_in_Nof t₀
    have hOpen_dom : IsOpen (Ioo (-R) R ×ˢ U_inv) := isOpen_Ioo.prod hOpen_U
    have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (Ψ_N N)) (t₀, x₀) :=
      (hΨN_props hN).1.contDiffAt (hOpen_dom.mem_nhds ⟨ht₀_R, hx₀⟩)
    have hev : Function.uncurry Φ =ᶠ[𝓝 (t₀, x₀)] Function.uncurry (Ψ_N N) := by
      filter_upwards [hOpen_dom.mem_nhds ⟨ht₀_R, hx₀⟩] with ⟨τ, y⟩ ⟨hτ, hy⟩
      exact hΦ_eq_ΨN hN τ hτ y hy
    exact (hΨ_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hΦ_mem : ∀ t : ℝ, ∀ x ∈ U_inv, Φ t x ∈ U_inv :=
    fun t x hx => (hΨN_props (hN_of_ge t)).2.1 t (ht_in_Nof t) x hx
  have hΦ_zero : ∀ x ∈ U_inv, Φ 0 x = x :=
    fun x hx => (hΨN_props (hN_of_ge 0)).2.2.1 x hx
  have hΦ_ode : ∀ t : ℝ, ∀ x ∈ U_inv, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t := by
    intro t x hx
    let N := N_of t
    have hN : 1 ≤ N := hN_of_ge t
    have ht_R : t ∈ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h) := ht_in_Nof t
    have hev : (fun s => Φ s x) =ᶠ[𝓝 t] (fun s => Ψ_N N s x) := by
      filter_upwards [Ioo_mem_nhds ht_R.1 ht_R.2] with s hs
      exact hΦ_eq_ΨN hN s hs x hx
    rw [hΦ_eq_ΨN hN t ht_R x hx]
    exact ((hΨN_props hN).2.2.2 t ht_R x hx).congr_of_eventuallyEq hev
  refine ⟨Φ, hΦ_sm, hΦ_mem, hΦ_zero, hΦ_ode, ?_⟩
  intro t s x hx
  let R_big : ℝ := |t| + |s| + 1
  have h0_big : (0 : ℝ) ∈ Ioo (-R_big) R_big :=
    ⟨by dsimp [R_big]; linarith [abs_nonneg t, abs_nonneg s],
     by dsimp [R_big]; linarith [abs_nonneg t, abs_nonneg s]⟩
  have ht_big : t ∈ Ioo (-R_big) R_big :=
    ⟨by dsimp [R_big]; linarith [neg_abs_le t, abs_nonneg s],
     by dsimp [R_big]; linarith [le_abs_self t, abs_nonneg s]⟩
  exact ode_solution_unique_on_Ioo hOpen hF1 h0_big
    (γ₁ := fun τ => Φ (τ + s) x) (γ₂ := fun τ => Φ τ (Φ s x))
    (fun τ _ => ⟨hW_Ω (hU_W (hΦ_mem (τ + s) x hx)), by
      have hc := (hΦ_ode (τ + s) x hx).scomp τ ((hasDerivAt_id τ).add_const s)
      rw [one_smul] at hc
      exact hc⟩)
    (fun τ _ => ⟨hW_Ω (hU_W (hΦ_mem τ (Φ s x) (hΦ_mem s x hx))),
      hΦ_ode τ (Φ s x) (hΦ_mem s x hx)⟩)
    (by rw [zero_add, hΦ_zero (Φ s x) (hΦ_mem s x hx)])
    ht_big

/-! ### Part 2: `C^∞` Parametric `[0, 2π]` Integration, Pole-Free `SO(2)` Cohomology, and Twisted Reslicing Diffeomorphism (`0 sorry`) -/

/-- **All-Order `C^∞` Smoothness of Parametric `[0, 2π]` Integrals (`0 sorry`)**:
For any `C^∞` map `K : E × ℝ → W` on `Ω_E ×ˢ univ` (`IsOpen Ω_E`, `E` finite-dimensional inner
product space, `W` Banach space), `x ↦ ∫ θ in 0..(2π), K(x, θ)` is `ContDiffOn ℝ (⊤ : ℕ∞)` on
`Ω_E`. Proved by smooth compact bump extension + `contDiff_postCompOdePath` + `volterraOdeCLM`. -/
theorem contDiffOn_parametric_twoPi_integral {E W : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Ω_E : Set E} (hOpen : IsOpen Ω_E)
    {K : E × ℝ → W} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K (Ω_E ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), K (x, θ)) Ω_E := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  intro x₀ hx₀
  rcases Metric.isOpen_iff.mp hOpen x₀ hx₀ with ⟨R₀, hR₀, hball_sub⟩
  let rIn : ℝ := R₀ / 3
  let rOut : ℝ := 2 * R₀ / 3
  have hrIn : 0 < rIn := by dsimp [rIn]; positivity
  have hrIn_lt : rIn < rOut := by dsimp [rIn, rOut]; linarith
  have hcball_out : closedBall x₀ rOut ⊆ Ω_E :=
    Subset.trans (closedBall_subset_ball (by dsimp [rOut]; linarith)) hball_sub
  let φ_x : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hrIn_lt⟩
  let φ_θ : ContDiffBump (Real.pi : ℝ) :=
    ⟨Real.pi + 1, Real.pi + 2, by positivity, by linarith⟩
  have hφx_base : ContDiff ℝ (⊤ : ℕ∞) (φ_x : E → ℝ) :=
    contDiff_const.contDiffBump contDiff_const contDiff_const contDiff_id
  have hφθ_base : ContDiff ℝ (⊤ : ℕ∞) (φ_θ : ℝ → ℝ) :=
    contDiff_const.contDiffBump contDiff_const contDiff_const contDiff_id
  have hφx_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => (φ_x : E → ℝ) p.1) :=
    hφx_base.comp contDiff_fst
  have hφθ_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => (φ_θ : ℝ → ℝ) p.2) :=
    hφθ_base.comp contDiff_snd
  let K_χ : E × ℝ → W := fun p => (φ_x p.1 * φ_θ p.2) • K p
  have hKχ_on : ContDiffOn ℝ (⊤ : ℕ∞) K_χ (Ω_E ×ˢ (Set.univ : Set ℝ)) :=
    (hφx_sm.mul hφθ_sm).contDiffOn.smul hK
  let B_supp : Set (E × ℝ) :=
    closedBall x₀ rOut ×ˢ closedBall Real.pi (Real.pi + 2)
  have hClosed_B : IsClosed B_supp := isClosed_closedBall.prod isClosed_closedBall
  have hB_sub : B_supp ⊆ Ω_E ×ˢ (Set.univ : Set ℝ) :=
    prod_mono hcball_out (subset_univ _)
  have hKχ_zero : ∀ p ∈ B_suppᶜ, K_χ p = 0 := by
    intro ⟨x, θ⟩ hp
    dsimp [K_χ]
    by_cases hx_b : x ∈ closedBall x₀ rOut
    · have hθ_not : θ ∉ closedBall Real.pi (Real.pi + 2) := fun hθ => hp ⟨hx_b, hθ⟩
      have hge : φ_θ.rOut ≤ dist θ Real.pi := by
        have h1 : ¬ dist θ Real.pi ≤ Real.pi + 2 := by simpa [mem_closedBall] using hθ_not
        dsimp [φ_θ]; linarith
      rw [φ_θ.zero_of_le_dist hge, mul_zero, zero_smul]
    · have hge : φ_x.rOut ≤ dist x x₀ := by
        have h1 : ¬ dist x x₀ ≤ rOut := by simpa [mem_closedBall] using hx_b
        dsimp [φ_x]; linarith
      rw [φ_x.zero_of_le_dist hge, zero_mul, zero_smul]
  have hKχ_ext : ContDiffOn ℝ (⊤ : ℕ∞) K_χ B_suppᶜ :=
    (contDiffOn_const (c := (0 : W))).congr hKχ_zero
  have hKχ_sm : ContDiff ℝ (⊤ : ℕ∞) K_χ := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ Ω_E ×ˢ (Set.univ : Set ℝ)
    · exact hKχ_on.contDiffAt ((hOpen.prod isOpen_univ).mem_nhds hp)
    · have hp_c : p ∈ B_suppᶜ := fun h => hp (hB_sub h)
      exact hKχ_ext.contDiffAt (hClosed_B.isOpen_compl.mem_nhds hp_c)
  -- Smooth affine path embedding x ↦ (s ↦ (x, π * (s + 1))) in OdePath (E × ℝ)
  let θ_offset : OdePath (E × ℝ) :=
    mkOdePath (fun s => ((0 : E), Real.pi * (s : ℝ) + Real.pi))
      (continuous_const.prodMk ((continuous_const.mul continuous_subtype_val).add continuous_const))
  let embedPath : E → OdePath (E × ℝ) :=
    fun x => constOdePathCLM (E × ℝ) (ContinuousLinearMap.inl ℝ E ℝ x) + θ_offset
  have hembed_sm : ContDiff ℝ (⊤ : ℕ∞) embedPath :=
    ((constOdePathCLM (E × ℝ)).comp (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.add contDiff_const
  let s_pos : OdeUnitIcc := ⟨1, by norm_num, by norm_num⟩
  let s_neg : OdeUnitIcc := ⟨-1, by norm_num, by norm_num⟩
  let ev_diff : OdePath W →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := fun η => η s_pos - η s_neg
        map_add' := fun η₁ η₂ => by
          change (η₁ s_pos + η₂ s_pos) - (η₁ s_neg + η₂ s_neg) =
            (η₁ s_pos - η₁ s_neg) + (η₂ s_pos - η₂ s_neg)
          abel
        map_smul' := fun c η => by
          change c • η s_pos - c • η s_neg = c • (η s_pos - η s_neg)
          rw [smul_sub] }
      2
      (fun η => by
        calc ‖η s_pos - η s_neg‖ ≤ ‖η s_pos‖ + ‖η s_neg‖ := norm_sub_le _ _
          _ ≤ ‖η‖ + ‖η‖ := add_le_add (BoundedContinuousFunction.norm_coe_le_norm η s_pos)
              (BoundedContinuousFunction.norm_coe_le_norm η s_neg)
          _ = 2 * ‖η‖ := (two_mul ‖η‖).symm)
  let I_χ : E → W := fun x =>
    Real.pi • ev_diff (volterraOdeCLM W (postCompOdePath K_χ hKχ_sm.continuous (embedPath x)))
  have hIχ_sm : ContDiff ℝ (⊤ : ℕ∞) I_χ :=
    contDiff_const.smul
      (ev_diff.contDiff.comp
        ((volterraOdeCLM W).contDiff.comp ((contDiff_postCompOdePath hKχ_sm).comp hembed_sm)))
  have hev_eq : (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), K (x, θ)) =ᶠ[𝓝 x₀] I_χ := by
    filter_upwards [Metric.ball_mem_nhds x₀ hrIn] with x hx
    have hx_cb : x ∈ closedBall x₀ rIn := ball_subset_closedBall hx
    let f_x : ℝ → W := fun τ => K_χ (embedPath x (clampOdeUnitIcc τ))
    have hf_cont : Continuous f_x :=
      hKχ_sm.continuous.comp ((embedPath x).continuous.comp continuous_clampOdeUnitIcc)
    have hdiff_int :
        ev_diff (volterraOdeCLM W (postCompOdePath K_χ hKχ_sm.continuous (embedPath x))) =
          ∫ τ in (-1 : ℝ)..1, K_χ (x, Real.pi * τ + Real.pi) := by
      change (∫ τ in (0 : ℝ)..(1 : ℝ), f_x τ) - (∫ τ in (0 : ℝ)..(-1 : ℝ), f_x τ) = _
      have h1 : (∫ τ in (0 : ℝ)..(1 : ℝ), f_x τ) - (∫ τ in (0 : ℝ)..(-1 : ℝ), f_x τ) =
          (∫ τ in (-1 : ℝ)..(0 : ℝ), f_x τ) + (∫ τ in (0 : ℝ)..(1 : ℝ), f_x τ) := by
        rw [intervalIntegral.integral_symm (-1 : ℝ) 0]
        abel
      rw [h1, intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 := by
        rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
      dsimp [f_x, embedPath, θ_offset]
      rw [clampOdeUnitIcc_eq_of_mem hτ_mem]
      change K_χ ((x, (0 : ℝ)) + ((0 : E), Real.pi * τ + Real.pi)) = _
      simp
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsub_int := intervalIntegral.integral_comp_mul_add
      (fun θ => K_χ (x, θ)) hpi_ne Real.pi (a := (-1 : ℝ)) (b := (1 : ℝ))
    have ha_end : Real.pi * (-1 : ℝ) + Real.pi = 0 := by ring
    have hb_end : Real.pi * (1 : ℝ) + Real.pi = 2 * Real.pi := by ring
    rw [ha_end, hb_end] at hsub_int
    dsimp [I_χ]
    rw [hdiff_int, hsub_int, smul_smul, mul_inv_cancel₀ hpi_ne, one_smul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rwa [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
    have hθ_cb : θ ∈ closedBall Real.pi (Real.pi + 1) := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
    dsimp [K_χ]
    rw [φ_x.one_of_mem_closedBall hx_cb, φ_θ.one_of_mem_closedBall hθ_cb, one_mul, one_smul]
  exact (hIχ_sm.contDiffAt.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- **Pole-Free `SO(2)` Cohomological Integral Operator (`0 sorry`)**:
`solveRotZCohomology3 F q = (1 / (2π)) ∫_0^{2π} (θ - π) F(rotZ3 θ q) dθ`.
Globally `C^∞` across both poles of `unitSphere2` and solves `(d/dα)|_{α=0} G(rotZ3 α q) = F q`
whenever `F` has zero `SO(2)` orbit mean. -/
def solveRotZCohomology3 (F : Vec3 → ℝ) (q : Vec3) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (θ - Real.pi) * F (rotZ3 θ q)

lemma contDiffOn_solveRotZCohomology3 {O_S2 : Set Vec3} (hOpen : IsOpen O_S2)
    (hrot : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    {F : Vec3 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O_S2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (solveRotZCohomology3 F) O_S2 := by
  have hrot_swap0 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry rotZ3 ∘ fun p : Vec3 × ℝ => (p.2, p.1)) :=
    contDiff_rotZ3.comp (contDiff_snd.prodMk contDiff_fst)
  have hrot_swap : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => rotZ3 p.2 p.1) := hrot_swap0
  have hF_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => F (rotZ3 p.2 p.1))
      (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    (hF.comp hrot_swap.contDiffOn fun ⟨q, θ⟩ ⟨hq, _⟩ => hrot θ hq).congr fun _ _ => rfl
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × ℝ => (p.2 - Real.pi) * F (rotZ3 p.2 p.1))
      (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    ((contDiff_snd.sub contDiff_const).contDiffOn.smul hF_comp).congr fun _ _ => rfl
  exact ((contDiffOn_const (c := (1 / (2 * Real.pi) : ℝ))).smul
    (contDiffOn_parametric_twoPi_integral hOpen hK)).congr fun _ _ => rfl

/-- Exact `SO(2)` rotational derivative of `solveRotZCohomology3 F` at every `q ∈ O_S2`,
including both poles (`0 sorry`). -/
theorem hasDerivAt_rotZ3_solveRotZCohomology3 {O_S2 : Set Vec3} (hOpen : IsOpen O_S2)
    (hrot : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    {F : Vec3 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O_S2)
    {q : Vec3} (hq : q ∈ O_S2) :
    HasDerivAt (fun α => solveRotZCohomology3 F (rotZ3 α q))
      (F q - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotZ3 θ q)) 0 := by
  let _ := hOpen
  let g₂ : ℝ → ℝ := fun u => F (rotZ3 u q)
  have hg₂_cont : Continuous g₂ := by
    have hF_cont : ContinuousOn F O_S2 := hF.continuousOn
    have hpair : Continuous (fun u : ℝ => (u, q)) := continuous_id.prodMk continuous_const
    have hpath : Continuous (fun u : ℝ => rotZ3 u q) := contDiff_rotZ3.continuous.comp hpair
    exact continuousOn_univ.mp (hF_cont.comp hpath.continuousOn fun u _ => hrot u hq)
  let g₁ : ℝ → ℝ := fun u => (u - Real.pi) * g₂ u
  have hg₁_cont : Continuous g₁ := (continuous_id.sub continuous_const).mul hg₂_cont
  let J₁ : ℝ → ℝ := fun α =>
    (∫ u in (0 : ℝ)..(2 * Real.pi + α), g₁ u) - (∫ u in (0 : ℝ)..α, g₁ u)
  let J₂ : ℝ → ℝ := fun α =>
    (∫ u in (0 : ℝ)..(2 * Real.pi + α), g₂ u) - (∫ u in (0 : ℝ)..α, g₂ u)
  have hrew : ∀ α : ℝ,
      solveRotZCohomology3 F (rotZ3 α q) = (1 / (2 * Real.pi)) * (J₁ α - α * J₂ α) := by
    intro α
    dsimp [solveRotZCohomology3]
    congr 1
    have hrot_eq :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (θ - Real.pi) * F (rotZ3 θ (rotZ3 α q))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((θ + α - Real.pi) * g₂ (θ + α) - α * g₂ (θ + α)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [g₂]
      rw [← rotZ3_add θ α q]
      ring
    have hc_a : Continuous (fun θ : ℝ => (θ + α - Real.pi) * g₂ (θ + α)) :=
      ((continuous_id.add continuous_const).sub continuous_const).mul
        (hg₂_cont.comp (continuous_id.add continuous_const))
    have hc_b : Continuous (fun θ : ℝ => α * g₂ (θ + α)) :=
      continuous_const.mul (hg₂_cont.comp (continuous_id.add continuous_const))
    rw [hrot_eq, intervalIntegral.integral_sub
      (hc_a.intervalIntegrable 0 (2 * Real.pi)) (hc_b.intervalIntegrable 0 (2 * Real.pi))]
    have hshift₁ := intervalIntegral.integral_comp_add_right g₁ α (a := (0 : ℝ)) (b := 2 * Real.pi)
    have hshift₂ := intervalIntegral.integral_comp_add_right g₂ α (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add] at hshift₁ hshift₂
    have hmul_α :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), α * g₂ (θ + α)) =
          α * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ (θ + α) :=
      intervalIntegral.integral_const_mul α _
    rw [hmul_α, hshift₂]
    have hg₁_comp : (fun θ : ℝ => (θ + α - Real.pi) * g₂ (θ + α)) = fun θ => g₁ (θ + α) := rfl
    rw [hg₁_comp, hshift₁]
    have hadj₁ : J₁ α = ∫ u in α..(2 * Real.pi + α), g₁ u := by
      dsimp [J₁]
      rw [sub_eq_iff_eq_add', ← intervalIntegral.integral_add_adjacent_intervals
        (hg₁_cont.intervalIntegrable 0 α) (hg₁_cont.intervalIntegrable α (2 * Real.pi + α))]
    have hadj₂ : J₂ α = ∫ u in α..(2 * Real.pi + α), g₂ u := by
      dsimp [J₂]
      rw [sub_eq_iff_eq_add', ← intervalIntegral.integral_add_adjacent_intervals
        (hg₂_cont.intervalIntegrable 0 α) (hg₂_cont.intervalIntegrable α (2 * Real.pi + α))]
    rw [← hadj₁, ← hadj₂]
  have hd_J₁ : HasDerivAt J₁ (2 * Real.pi * F q) 0 := by
    let P₁ : ℝ → ℝ := fun w => ∫ u in (0 : ℝ)..w, g₁ u
    have hd_a : HasDerivAt (fun α : ℝ => P₁ (2 * Real.pi + α)) (g₁ (2 * Real.pi + 0)) 0 := by
      have hp : HasDerivAt P₁ (g₁ (2 * Real.pi + 0)) (2 * Real.pi + 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg₁_cont.intervalIntegrable 0 (2 * Real.pi + 0))
          (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 (2 * Real.pi + 0)))
          hg₁_cont.continuousAt
      have hsh : HasDerivAt (fun α : ℝ => 2 * Real.pi + α) 1 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).const_add (2 * Real.pi)
        exact h1
      have hc := hp.scomp (0 : ℝ) hsh
      rw [one_smul] at hc
      exact hc
    have hd_b : HasDerivAt P₁ (g₁ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (hg₁_cont.intervalIntegrable 0 0)
        (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hg₁_cont.continuousAt
    have hd_sub := hd_a.sub hd_b
    have hval : g₁ (2 * Real.pi + 0) - g₁ 0 = 2 * Real.pi * F q := by
      dsimp [g₁, g₂]
      rw [add_zero, rotZ3_two_pi, rotZ3_zero]
      ring
    rwa [hval] at hd_sub
  have hd_J₂ : HasDerivAt J₂ 0 0 := by
    let P₂ : ℝ → ℝ := fun w => ∫ u in (0 : ℝ)..w, g₂ u
    have hd_a : HasDerivAt (fun α : ℝ => P₂ (2 * Real.pi + α)) (g₂ (2 * Real.pi + 0)) 0 := by
      have hp : HasDerivAt P₂ (g₂ (2 * Real.pi + 0)) (2 * Real.pi + 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg₂_cont.intervalIntegrable 0 (2 * Real.pi + 0))
          (hg₂_cont.stronglyMeasurableAtFilter volume (𝓝 (2 * Real.pi + 0)))
          hg₂_cont.continuousAt
      have hsh : HasDerivAt (fun α : ℝ => 2 * Real.pi + α) 1 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).const_add (2 * Real.pi)
        exact h1
      have hc := hp.scomp (0 : ℝ) hsh
      rw [one_smul] at hc
      exact hc
    have hd_b : HasDerivAt P₂ (g₂ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (hg₂_cont.intervalIntegrable 0 0)
        (hg₂_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hg₂_cont.continuousAt
    have hd_sub := hd_a.sub hd_b
    have hval : g₂ (2 * Real.pi + 0) - g₂ 0 = 0 := by
      dsimp [g₂]
      rw [add_zero, rotZ3_two_pi, rotZ3_zero, sub_self]
    rwa [hval] at hd_sub
  have hd_prod : HasDerivAt (fun α : ℝ => α * J₂ α) (J₂ 0) 0 := by
    have hm : HasDerivAt (fun α : ℝ => α • J₂ α) ((0 : ℝ) • (0 : ℝ) + (1 : ℝ) • J₂ 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul hd_J₂
    have hv : (0 : ℝ) • (0 : ℝ) + (1 : ℝ) • J₂ 0 = J₂ 0 := by simp
    rw [hv] at hm
    exact hm
  have hJ₂_0 : J₂ 0 = ∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotZ3 θ q) := by
    dsimp [J₂, g₂]
    rw [add_zero, intervalIntegral.integral_same, sub_zero]
  rw [hJ₂_0] at hd_prod
  have hd_comb := (hd_J₁.sub hd_prod).const_mul (1 / (2 * Real.pi))
  have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have htarget :
      (1 / (2 * Real.pi)) * (2 * Real.pi * F q - ∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotZ3 θ q)) =
        F q - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotZ3 θ q) := by
    rw [mul_sub, ← mul_assoc, one_div_mul_cancel hpi_ne, one_mul]
  rw [htarget] at hd_comb
  exact hd_comb.congr_of_eventuallyEq (Filter.Eventually.of_forall hrew)

/-- **Global `C^∞` Inverse of an `SO(2)`-Twisted Diffeomorphism `Θ(p) = rotZ3 (w p) p` (`0 sorry`)**:
On any `SO(2)`-invariant open shell `O_S2 ⊆ Vec3`, if `w : Vec3 → ℝ` is `C^∞` on `O_S2` and
satisfies `1 + (d/dα)|_{α=0} w(rotZ3 α p) > 0` for all `p ∈ O_S2`, then `Θ(p) := rotZ3 (w p) p`
is a global `C^∞` diffeomorphism of `O_S2` onto `O_S2` (and of `unitSphere2` onto `unitSphere2`),
with inverse `Θ_inv(q) := rotZ3 (-τ_inv q) q` where `τ_inv : Vec3 → ℝ` is `C^∞` on `O_S2` and
satisfies `τ_inv(Θ p) = w p` and `τ_inv q = w(Θ_inv q)`. -/
theorem exists_contDiffOn_rotZTwist_inverse {O_S2 : Set Vec3}
    (hOpen : IsOpen O_S2) (hrot : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    {w : Vec3 → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w O_S2)
    (hdw_pos : ∀ p ∈ O_S2, ∃ dw : ℝ, HasDerivAt (fun α => w (rotZ3 α p)) dw 0 ∧ 0 < 1 + dw) :
    ∃ τ_inv : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τ_inv O_S2 ∧
      (∀ q ∈ O_S2, τ_inv q = w (rotZ3 (-τ_inv q) q)) ∧
      (∀ p ∈ O_S2, τ_inv (rotZ3 (w p) p) = w p) ∧
      (∀ q ∈ O_S2, rotZ3 (w (rotZ3 (-τ_inv q) q)) (rotZ3 (-τ_inv q) q) = q) ∧
      (∀ p ∈ O_S2, rotZ3 (-τ_inv (rotZ3 (w p) p)) (rotZ3 (w p) p) = p) := by
  classical
  have hdw_all : ∀ p : Vec3,
      ∃ dw : ℝ, p ∈ O_S2 → HasDerivAt (fun α => w (rotZ3 α p)) dw 0 ∧ 0 < 1 + dw := by
    intro p
    by_cases hp : p ∈ O_S2
    · rcases hdw_pos p hp with ⟨dw, h⟩
      exact ⟨dw, fun _ => h⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose dw_fn hdw_spec using hdw_all
  have hdw_deriv : ∀ p ∈ O_S2, HasDerivAt (fun α => w (rotZ3 α p)) (dw_fn p) 0 :=
    fun p hp => (hdw_spec p hp).1
  have hdw_gt : ∀ p ∈ O_S2, 0 < 1 + dw_fn p :=
    fun p hp => (hdw_spec p hp).2
  -- Step 1: For every q ∈ O_S2, τ ↦ g_q(τ) := τ - w(rotZ3 (-τ) q) has derivative 1 + dw > 0,
  -- is strictly increasing on ℝ, and takes negative and positive values, hence has a unique zero.
  have hg_deriv : ∀ q ∈ O_S2, ∀ τ : ℝ,
      HasDerivAt (fun s => s - w (rotZ3 (-s) q)) (1 + dw_fn (rotZ3 (-τ) q)) τ := by
    intro q hq τ
    let p_τ : Vec3 := rotZ3 (-τ) q
    have hp_τ : p_τ ∈ O_S2 := hrot (-τ) hq
    have hd0 : HasDerivAt (fun α => w (rotZ3 α p_τ)) (dw_fn p_τ) 0 := hdw_deriv p_τ hp_τ
    let sh : ℝ → ℝ := fun s => τ - s
    have hsh0 : sh τ = 0 := sub_self τ
    have hd0' : HasDerivAt (fun α => w (rotZ3 α p_τ)) (dw_fn p_τ) (sh τ) := by rwa [hsh0]
    have hsh_d : HasDerivAt sh (-1) τ := by
      have h1 : HasDerivAt sh (0 - 1) τ := (hasDerivAt_const τ τ).sub (hasDerivAt_id τ)
      have hv : (0 : ℝ) - 1 = -1 := by norm_num
      rwa [hv] at h1
    have hc : HasDerivAt (fun s => w (rotZ3 (sh s) p_τ)) ((-1 : ℝ) • dw_fn p_τ) τ :=
      hd0'.scomp τ hsh_d
    have hcongr : (fun s => w (rotZ3 (sh s) p_τ)) = fun s => w (rotZ3 (-s) q) := by
      ext s; dsimp [sh, p_τ]; rw [← rotZ3_add (τ - s) (-τ) q]; ring_nf
    rw [hcongr] at hc
    have hsub : HasDerivAt (fun s => s - w (rotZ3 (-s) q)) (1 - (-1 : ℝ) • dw_fn p_τ) τ :=
      (hasDerivAt_id τ).sub hc
    have hval : 1 - (-1 : ℝ) • dw_fn p_τ = 1 + dw_fn (rotZ3 (-τ) q) := by
      dsimp [p_τ]; ring
    rwa [hval] at hsub
  have hg_strictMono : ∀ q ∈ O_S2, StrictMono (fun s : ℝ => s - w (rotZ3 (-s) q)) := by
    intro q hq
    refine strictMono_of_deriv_pos ?_
    intro τ
    rw [(hg_deriv q hq τ).deriv]
    exact hdw_gt (rotZ3 (-τ) q) (hrot (-τ) hq)
  have hexists_root : ∀ q ∈ O_S2, ∃! τ : ℝ, τ - w (rotZ3 (-τ) q) = 0 := by
    intro q hq
    have hpath_neg0 : Continuous (Function.uncurry rotZ3 ∘ fun s : ℝ => (-s, q)) :=
      contDiff_rotZ3.continuous.comp (continuous_neg.prodMk continuous_const)
    have hpath_neg : Continuous (fun s : ℝ => rotZ3 (-s) q) := hpath_neg0
    have hw_cont : Continuous (fun s : ℝ => w (rotZ3 (-s) q)) :=
      continuousOn_univ.mp
        ((hw.continuousOn.comp hpath_neg.continuousOn fun s _ => hrot (-s) hq).congr
          fun _ _ => rfl)
    let K_orb : Set Vec3 := (fun θ : ℝ => rotZ3 θ q) '' Set.Icc (0 : ℝ) (2 * Real.pi)
    have hpath_id0 : Continuous (Function.uncurry rotZ3 ∘ fun θ : ℝ => (θ, q)) :=
      contDiff_rotZ3.continuous.comp (continuous_id.prodMk continuous_const)
    have hpath_id : Continuous (fun θ : ℝ => rotZ3 θ q) := hpath_id0
    have hK_comp : IsCompact K_orb := isCompact_Icc.image hpath_id
    have hK_sub : K_orb ⊆ O_S2 := by
      rintro _ ⟨θ, _, rfl⟩; exact hrot θ hq
    rcases hK_comp.exists_bound_of_continuousOn (hw.continuousOn.mono hK_sub) with ⟨M, hM⟩
    let R_b : ℝ := max M 0 + 1
    have hbound_all : ∀ s : ℝ, |w (rotZ3 (-s) q)| ≤ max M 0 := by
      intro s
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      let θ₀ : ℝ := (-s) - (2 * Real.pi) * (Int.floor ((-s) / (2 * Real.pi)) : ℝ)
      have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have hle := (le_div_iff₀ hpi_pos).mp (Int.floor_le ((-s) / (2 * Real.pi)))
          dsimp [θ₀]; linarith
        · have hlt := (div_lt_iff₀ hpi_pos).mp (Int.lt_floor_add_one ((-s) / (2 * Real.pi)))
          dsimp [θ₀]; linarith
      have hrot_per : ∀ k : ℤ, ∀ α : ℝ, rotZ3 (α + (2 * Real.pi) * (k : ℝ)) q = rotZ3 α q := by
        intro k α
        have hmul : (2 * Real.pi) * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := mul_comm _ _
        rw [hmul]
        ext i; fin_cases i <;>
          simp [rotZ3, mkVec3, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      have hrot_eq : rotZ3 (-s) q = rotZ3 θ₀ q := by
        have hsum : -s = θ₀ + (2 * Real.pi) * (Int.floor ((-s) / (2 * Real.pi)) : ℝ) := by
          dsimp [θ₀]; ring
        conv_lhs => rw [hsum]
        exact hrot_per _ θ₀
      rw [hrot_eq, ← Real.norm_eq_abs]
      exact le_trans (hM (rotZ3 θ₀ q) ⟨θ₀, hθ₀_mem, rfl⟩) (le_max_left M 0)
    let g_q : ℝ → ℝ := fun s => s - w (rotZ3 (-s) q)
    have hg_cont : Continuous g_q := continuous_id.sub hw_cont
    have hg_neg : g_q (-R_b) ≤ 0 := by
      have hb := (abs_le.mp (hbound_all (-R_b))).1
      dsimp [g_q, R_b]; linarith
    have hg_pos : 0 ≤ g_q R_b := by
      have hb := (abs_le.mp (hbound_all R_b)).2
      dsimp [g_q, R_b]; linarith
    have hR_le : -R_b ≤ R_b := by
      have h0 : 0 ≤ max M 0 := le_max_right M 0
      dsimp [R_b]; linarith
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g_q (-R_b)) (g_q R_b) := ⟨hg_neg, hg_pos⟩
    rcases intermediate_value_Icc hR_le hg_cont.continuousOn hzero_mem with ⟨τ₀, _, hτ₀⟩
    exact ⟨τ₀, hτ₀, fun τ₁ hτ₁ => (hg_strictMono q hq).injective (hτ₁.trans hτ₀.symm)⟩
  let τ_inv : Vec3 → ℝ := fun q =>
    if hq : q ∈ O_S2 then Classical.choose (hexists_root q hq) else 0
  have hτ_root : ∀ q ∈ O_S2, τ_inv q - w (rotZ3 (-τ_inv q) q) = 0 := by
    intro q hq
    dsimp [τ_inv]
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact (Classical.choose_spec (hexists_root q hq)).1
  have hτ_uniq : ∀ q ∈ O_S2, ∀ τ : ℝ, τ - w (rotZ3 (-τ) q) = 0 → τ = τ_inv q := by
    intro q hq τ hτ
    dsimp [τ_inv]
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact (Classical.choose_spec (hexists_root q hq)).2 τ hτ
  -- Step 2: Smoothness ContDiffOn ℝ ⊤ τ_inv O_S2 via Inverse Function Theorem on Vec3 × ℝ
  have hτ_sm : ContDiffOn ℝ (⊤ : ℕ∞) τ_inv O_S2 := by
    intro q₀ hq₀
    let τ₀ : ℝ := τ_inv q₀
    let U_dom : Set (Vec3 × ℝ) := O_S2 ×ˢ (Set.univ : Set ℝ)
    have hOpen_U : IsOpen U_dom := hOpen.prod isOpen_univ
    have hu₀_U : (q₀, τ₀) ∈ U_dom := ⟨hq₀, trivial⟩
    let Φ_map : Vec3 × ℝ → Vec3 × ℝ :=
      fun u => (u.1, u.2 - w (rotZ3 (-u.2) u.1))
    have hrot_neg0 : ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry rotZ3 ∘ fun u : Vec3 × ℝ => (-u.2, u.1)) :=
      contDiff_rotZ3.comp (contDiff_snd.neg.prodMk contDiff_fst)
    have hrot_neg : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec3 × ℝ => rotZ3 (-u.2) u.1) := hrot_neg0
    have hw_comp_rn : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 × ℝ => w (rotZ3 (-u.2) u.1)) U_dom :=
      (hw.comp hrot_neg.contDiffOn fun ⟨q, s⟩ ⟨hq, _⟩ => hrot (-s) hq).congr fun _ _ => rfl
    have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ_map U_dom :=
      contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub hw_comp_rn)
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_map (q₀, τ₀) :=
      hΦ_sm.contDiffAt (hOpen_U.mem_nhds hu₀_U)
    -- Derivative of Φ_map at (q₀, τ₀) has form (δq, δs) ↦ (δq, A δq + c₀ δs) with c₀ > 0
    have hdΦ_diff : DifferentiableAt ℝ Φ_map (q₀, τ₀) := hΦ_at.differentiableAt (by simp)
    let L : Vec3 × ℝ →L[ℝ] Vec3 × ℝ := fderiv ℝ Φ_map (q₀, τ₀)
    have hdΦ_L : HasFDerivAt Φ_map L (q₀, τ₀) := hdΦ_diff.hasFDerivAt
    have hL_fst : ∀ v : Vec3 × ℝ, (L v).1 = v.1 := by
      intro v
      have h1 : HasFDerivAt (Prod.fst ∘ Φ_map)
          ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp L) (q₀, τ₀) :=
        (ContinuousLinearMap.fst ℝ Vec3 ℝ).hasFDerivAt.comp (q₀, τ₀) hdΦ_L
      have h2 : HasFDerivAt (fun u : Vec3 × ℝ => u.1)
          (ContinuousLinearMap.fst ℝ Vec3 ℝ) (q₀, τ₀) :=
        (ContinuousLinearMap.fst ℝ Vec3 ℝ).hasFDerivAt
      exact congr_arg (fun T => T v) (h1.unique h2)
    let c₀ : ℝ := 1 + dw_fn (rotZ3 (-τ₀) q₀)
    have hc₀_pos : 0 < c₀ := hdw_gt (rotZ3 (-τ₀) q₀) (hrot (-τ₀) hq₀)
    have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
    have hL_01 : (L (0, 1)).2 = c₀ := by
      have hcurve : HasDerivAt (fun s : ℝ => (q₀, s)) ((0 : Vec3), (1 : ℝ)) τ₀ :=
        (hasDerivAt_const τ₀ q₀).prodMk (hasDerivAt_id τ₀)
      have hcomp : HasDerivAt (fun s : ℝ => (Φ_map (q₀, s)).2)
          (((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp L) ((0 : Vec3), (1 : ℝ))) τ₀ :=
        (((ContinuousLinearMap.snd ℝ Vec3 ℝ).hasFDerivAt.comp (q₀, τ₀) hdΦ_L).comp_hasDerivAt
          τ₀ hcurve)
      exact hcomp.unique (hg_deriv q₀ hq₀ τ₀)
    let A_q : Vec3 →L[ℝ] ℝ :=
      ((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp L).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)
    have hL_snd : ∀ v : Vec3 × ℝ, (L v).2 = A_q v.1 + c₀ * v.2 := by
      intro ⟨dq, ds⟩
      have hdecomp : (dq, ds) = (dq, (0 : ℝ)) + ds • ((0 : Vec3), (1 : ℝ)) := by
        ext <;> simp
      calc (L (dq, ds)).2
          = (L ((dq, (0 : ℝ)) + ds • ((0 : Vec3), (1 : ℝ)))).2 := by rw [← hdecomp]
        _ = (L (dq, 0)).2 + ds * (L (0, 1)).2 := by
              rw [map_add, map_smul]; rfl
        _ = A_q dq + c₀ * ds := by
              rw [hL_01, mul_comm ds c₀]; rfl
    let L_inv : Vec3 × ℝ →L[ℝ] Vec3 × ℝ :=
      (ContinuousLinearMap.fst ℝ Vec3 ℝ).prod
        (c₀⁻¹ • (ContinuousLinearMap.snd ℝ Vec3 ℝ -
          A_q.comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)))
    let L_equiv : (Vec3 × ℝ) ≃L[ℝ] (Vec3 × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse L L_inv
        (fun ⟨dq, ds⟩ => by
          refine Prod.ext (hL_fst (dq, ds)) ?_
          change c₀⁻¹ * ((L (dq, ds)).2 - A_q (L (dq, ds)).1) = ds
          rw [hL_fst, hL_snd]
          field_simp [hc₀_ne]
          ring)
        (fun ⟨dq, dw_v⟩ => by
          have hfst := hL_fst (L_inv (dq, dw_v))
          have hLinv1 : (L_inv (dq, dw_v)).1 = dq := rfl
          have hLinv2 : (L_inv (dq, dw_v)).2 = c₀⁻¹ * (dw_v - A_q dq) := rfl
          refine Prod.ext (hfst.trans hLinv1) ?_
          rw [hL_snd, hLinv1, hLinv2]
          field_simp [hc₀_ne]
          ring)
    have hL_coe : (L_equiv : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) = L :=
      ContinuousLinearMap.ext fun _ => rfl
    have hdΦ_equiv : HasFDerivAt Φ_map (L_equiv : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) (q₀, τ₀) := by
      rwa [hL_coe]
    let e₀ := hΦ_at.toOpenPartialHomeomorph Φ_map hdΦ_equiv (by simp)
    have hgood : (fderiv ℝ Φ_map (q₀, τ₀)).IsInvertible := ⟨L_equiv, rfl⟩
    have hfd_contAt : ContinuousAt (fderiv ℝ Φ_map) (q₀, τ₀) :=
      (hΦ_sm.continuousOn_fderiv_of_isOpen hOpen_U (by simp)).continuousAt
        (hOpen_U.mem_nhds hu₀_U)
    have hev_inv : ∀ᶠ u in 𝓝 (q₀, τ₀), (fderiv ℝ Φ_map u).IsInvertible :=
      hfd_contAt.tendsto.eventually hgood.eventually_nhds
    rcases _root_.mem_nhds_iff.mp (Filter.inter_mem (hOpen_U.mem_nhds hu₀_U) hev_inv) with
      ⟨W_inv, hW_sub, hOpenW, hu₀_W⟩
    let e := e₀.restrOpen W_inv hOpenW
    have hu₀_src : (q₀, τ₀) ∈ e.source :=
      ⟨hΦ_at.mem_toOpenPartialHomeomorph_source hdΦ_equiv (by simp), hu₀_W⟩
    have hΦ_u0 : Φ_map (q₀, τ₀) = (q₀, 0) := Prod.ext rfl (hτ_root q₀ hq₀)
    have hv₀_tgt : (q₀, (0 : ℝ)) ∈ e.target := by
      have hm := e.map_source hu₀_src
      change Φ_map (q₀, τ₀) ∈ e.target at hm
      rwa [hΦ_u0] at hm
    have he_symm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (e.symm : Vec3 × ℝ → Vec3 × ℝ) e.target := by
      intro z hz
      have hy : e.symm z ∈ e.source := e.map_target hz
      have hy_U : e.symm z ∈ U_dom := (hW_sub hy.2).1
      rcases (hW_sub hy.2).2 with ⟨Q_eq, hQ⟩
      have hΦ_y : ContDiffAt ℝ (⊤ : ℕ∞) Φ_map (e.symm z) :=
        hΦ_sm.contDiffAt (hOpen_U.mem_nhds hy_U)
      have hdy : HasFDerivAt (e : Vec3 × ℝ → Vec3 × ℝ)
          (Q_eq : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) (e.symm z) := by
        change HasFDerivAt Φ_map (Q_eq : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) (e.symm z)
        rw [hQ]
        exact (hΦ_y.differentiableAt (by simp)).hasFDerivAt
      exact (e.contDiffAt_symm hz hdy hΦ_y).contDiffWithinAt
    let ins0 : Vec3 →L[ℝ] Vec3 × ℝ := ContinuousLinearMap.inl ℝ Vec3 ℝ
    let O_q : Set Vec3 := O_S2 ∩ ins0 ⁻¹' e.target
    have hOpen_Oq : IsOpen O_q := hOpen.inter (e.open_target.preimage ins0.continuous)
    have hq₀_Oq : q₀ ∈ O_q := ⟨hq₀, hv₀_tgt⟩
    let σ_loc : Vec3 → ℝ := fun q => (e.symm (ins0 q)).2
    have hσ_at : ContDiffAt ℝ (⊤ : ℕ∞) σ_loc q₀ :=
      (contDiff_snd.comp_contDiffOn
        (he_symm_sm.comp ins0.contDiff.contDiffOn fun _ hq => hq.2)).contDiffAt
        (hOpen_Oq.mem_nhds hq₀_Oq)
    have hev_τ : τ_inv =ᶠ[𝓝 q₀] σ_loc := by
      filter_upwards [hOpen_Oq.mem_nhds hq₀_Oq] with q hq
      have hrinv : Φ_map (e.symm (q, 0)) = (q, 0) := e.right_inv hq.2
      have h1 : (e.symm (q, 0)).1 = q := congr_arg Prod.fst hrinv
      have h2 : (e.symm (q, 0)).2 - w (rotZ3 (-(e.symm (q, 0)).2) (e.symm (q, 0)).1) = 0 :=
        congr_arg Prod.snd hrinv
      rw [h1] at h2
      exact (hτ_uniq q hq.1 (σ_loc q) h2).symm
    exact (hσ_at.congr_of_eventuallyEq hev_τ).contDiffWithinAt
  -- Step 3: Algebraic inverse identities
  have hτ_eq_w : ∀ q ∈ O_S2, τ_inv q = w (rotZ3 (-τ_inv q) q) :=
    fun q hq => sub_eq_zero.mp (hτ_root q hq)
  have hτ_comp : ∀ p ∈ O_S2, τ_inv (rotZ3 (w p) p) = w p := by
    intro p hp
    have hΘp : rotZ3 (w p) p ∈ O_S2 := hrot (w p) hp
    refine (hτ_uniq (rotZ3 (w p) p) hΘp (w p) ?_).symm
    rw [← rotZ3_add (-w p) (w p) p, neg_add_cancel, rotZ3_zero, sub_self]
  refine ⟨τ_inv, hτ_sm, hτ_eq_w, hτ_comp, ?_, ?_⟩
  · intro q hq
    rw [← hτ_eq_w q hq, ← rotZ3_add (τ_inv q) (-τ_inv q) q, add_neg_cancel, rotZ3_zero]
  · intro p hp
    rw [hτ_comp p hp, ← rotZ3_add (-w p) (w p) p, neg_add_cancel, rotZ3_zero]

/-! ### Part 3: Calculus Hairy Ball Theorem on `unitSphere2` (`0 sorry`) -/

/-- `(√(1 + t²))³` cannot agree with any cubic polynomial `c₀ + c₁ t + c₂ t² + c₃ t³` on `(-δ, δ)`
for `δ > 0` (`0 sorry`). -/
private lemma not_sqrt_one_add_sq_cubed_eq_cubic {c₀ c₁ c₂ c₃ δ : ℝ}
    (hδ : 0 < δ)
    (hpoly : ∀ t : ℝ, |t| < δ →
      (Real.sqrt (1 + t ^ 2)) ^ 3 = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) :
    False := by
  let τ : ℝ := min (δ / 3) (1 / 4)
  have hτ_pos : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ_le : τ ≤ 1 / 4 := min_le_right _ _
  have hτ_le_δ : τ ≤ δ / 3 := min_le_left _ _
  have h0 := hpoly 0 (by rw [abs_zero]; exact hδ)
  have hp1 := hpoly τ (by rw [abs_of_pos hτ_pos]; linarith)
  have hm1 := hpoly (-τ) (by rw [abs_neg, abs_of_pos hτ_pos]; linarith)
  have hp2 := hpoly (2 * τ) (by rw [abs_of_pos (by linarith)]; linarith)
  have hm2 := hpoly (-(2 * τ)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hc0 : c₀ = 1 := by
    have hs0 : (Real.sqrt (1 + (0 : ℝ) ^ 2)) ^ 3 = 1 := by norm_num
    linarith [h0, hs0]
  let u : ℝ := τ ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hτ_pos
  have hu_le : u ≤ 1 / 16 := by dsimp [u]; nlinarith
  have hrel : 2 * (Real.sqrt (1 + 4 * u)) ^ 3 + 6 = 8 * (Real.sqrt (1 + u)) ^ 3 := by
    have he1 : 1 + (-τ) ^ 2 = 1 + u := by dsimp [u]; ring
    have he2 : 1 + (2 * τ) ^ 2 = 1 + 4 * u := by dsimp [u]; ring
    have he3 : 1 + (-(2 * τ)) ^ 2 = 1 + 4 * u := by dsimp [u]; ring
    have he0 : 1 + τ ^ 2 = 1 + u := rfl
    rw [he0] at hp1
    rw [he1] at hm1
    rw [he2] at hp2
    rw [he3] at hm2
    linarith [hp1, hm1, hp2, hm2, hc0]
  have hub : (Real.sqrt (1 + u)) ^ 3 ≤ (1 + u / 2) ^ 3 := by
    have hs : Real.sqrt (1 + u) ≤ 1 + u / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 3
  have hlb : (1 + 2 * u - 2 * u ^ 2) ^ 3 ≤ (Real.sqrt (1 + 4 * u)) ^ 3 := by
    have hnn : 0 ≤ 1 + 2 * u - 2 * u ^ 2 := by nlinarith
    have hsq : (1 + 2 * u - 2 * u ^ 2) ^ 2 ≤ 1 + 4 * u := by
      have hdiff : 1 + 4 * u - (1 + 2 * u - 2 * u ^ 2) ^ 2 = 4 * u ^ 3 * (2 - u) := by ring
      have hpos : 0 ≤ 4 * u ^ 3 * (2 - u) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu_pos.le 3)) (by linarith)
      linarith
    exact pow_le_pow_left₀ hnn (Real.le_sqrt_of_sq_le hsq) 3
  have hgap : 8 * (1 + u / 2) ^ 3 < 2 * (1 + 2 * u - 2 * u ^ 2) ^ 3 + 6 := by
    have hdiff : 2 * (1 + 2 * u - 2 * u ^ 2) ^ 3 + 6 - 8 * (1 + u / 2) ^ 3 =
        u ^ 2 * (6 - 33 * u - 24 * u ^ 2 + 48 * u ^ 3 - 16 * u ^ 4) := by ring
    have hu2 : u ^ 2 ≤ 1 / 256 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
    have hu4 : u ^ 4 ≤ 1 / 65536 := by nlinarith
    have hfac : 0 < 6 - 33 * u - 24 * u ^ 2 + 48 * u ^ 3 - 16 * u ^ 4 := by linarith
    have hpos : 0 < u ^ 2 * (6 - 33 * u - 24 * u ^ 2 + 48 * u ^ 3 - 16 * u ^ 4) :=
      mul_pos (sq_pos_of_pos hu_pos) hfac
    linarith
  linarith

private def clmMat3 (A : Vec3 →L[ℝ] Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  LinearMap.toMatrix b b (A : Vec3 →ₗ[ℝ] Vec3)

private def clmDetCoeff1 (A : Vec3 →L[ℝ] Vec3) : ℝ :=
  let m := clmMat3 A
  m 0 0 + m 1 1 + m 2 2

private def clmDetCoeff2 (A : Vec3 →L[ℝ] Vec3) : ℝ :=
  let m := clmMat3 A
  (m 0 0 * m 1 1 - m 0 1 * m 1 0) +
  (m 0 0 * m 2 2 - m 0 2 * m 2 0) +
  (m 1 1 * m 2 2 - m 1 2 * m 2 1)

private def clmDetCoeff3 (A : Vec3 →L[ℝ] Vec3) : ℝ :=
  let m := clmMat3 A
  m 0 0 * m 1 1 * m 2 2 - m 0 0 * m 1 2 * m 2 1 -
  m 0 1 * m 1 0 * m 2 2 + m 0 1 * m 1 2 * m 2 0 +
  m 0 2 * m 1 0 * m 2 1 - m 0 2 * m 1 1 * m 2 0

private lemma det_id_add_smul_vec3 (A : Vec3 →L[ℝ] Vec3) (t : ℝ) :
    (ContinuousLinearMap.id ℝ Vec3 + t • A).det =
      1 + clmDetCoeff1 A * t + clmDetCoeff2 A * t ^ 2 + clmDetCoeff3 A * t ^ 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : (ContinuousLinearMap.id ℝ Vec3 + t • A).det =
      (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ Vec3 + t • A : Vec3 →L[ℝ] Vec3) :
        Vec3 →ₗ[ℝ] Vec3)).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [hdet]
  have hcoe : ((ContinuousLinearMap.id ℝ Vec3 + t • A : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
      LinearMap.id + t • (A : Vec3 →ₗ[ℝ] Vec3) := rfl
  rw [hcoe, map_add, map_smul, LinearMap.toMatrix_id]
  change ((1 : Matrix (Fin 3) (Fin 3) ℝ) + t • clmMat3 A).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_ne_one]
  dsimp [clmDetCoeff1, clmDetCoeff2, clmDetCoeff3]
  ring

private lemma clmMat3_eq_inner (A : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    clmMat3 A i j =
      inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
        (A ((EuclideanSpace.basisFun (Fin 3) ℝ) j)) := by
  dsimp [clmMat3]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private lemma continuous_clmMat3_entry (i j : Fin 3) :
    Continuous (fun A : Vec3 →L[ℝ] Vec3 => clmMat3 A i j) := by
  have heq : (fun A : Vec3 →L[ℝ] Vec3 => clmMat3 A i j) =
      fun A : Vec3 →L[ℝ] Vec3 =>
        inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
          (A ((EuclideanSpace.basisFun (Fin 3) ℝ) j)) := by
    ext A; exact clmMat3_eq_inner A i j
  rw [heq]
  exact continuous_const.inner (continuous_id.clm_apply continuous_const)

private lemma abs_clmMat3_entry_le (A : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    |clmMat3 A i j| ≤ ‖A‖ := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [clmMat3_eq_inner]
  calc |inner ℝ (ob i) (A (ob j))|
      ≤ ‖ob i‖ * ‖A (ob j)‖ := abs_real_inner_le_norm _ _
    _ = ‖A (ob j)‖ := by rw [ob.orthonormal.1 i, one_mul]
    _ ≤ ‖A‖ * ‖ob j‖ := A.le_opNorm (ob j)
    _ = ‖A‖ := by rw [ob.orthonormal.1 j, mul_one]

/-- **Milnor's 3D Calculus Hairy Ball Theorem on `unitSphere2` (`0 sorry`)**:
Every `C¹` vector field `u_s : Vec3 → Vec3` on an open neighborhood `O_S2` of `unitSphere2` that
is everywhere tangent to `unitSphere2` (`⟨q, u_s q⟩ = 0` for all `q ∈ unitSphere2`) vanishes at
some point `q ∈ unitSphere2`. -/
theorem exists_zero_of_smooth_tangent_field_on_unitSphere2
    {O_S2 : Set Vec3} {u_s : Vec3 → Vec3}
    (hO_open : IsOpen O_S2) (hS2_sub : unitSphere2 ⊆ O_S2)
    (hu_C1 : ContDiffOn ℝ 1 u_s O_S2)
    (hu_tan : ∀ q ∈ unitSphere2, inner ℝ q (u_s q) = 0) :
    ∃ q ∈ unitSphere2, u_s q = 0 := by
  by_contra h_no
  have h_all : ∀ q ∈ unitSphere2, u_s q ≠ 0 := fun q hq h0 => h_no ⟨q, hq, h0⟩
  let π_S : Vec3 → Vec3 := fun x => ‖x‖⁻¹ • x
  have hπ_mem : ∀ {x : Vec3}, x ≠ 0 → π_S x ∈ unitSphere2 := by
    intro x hx
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hπ_C1 : ∀ {x : Vec3}, x ≠ 0 → ContDiffAt ℝ 1 π_S x := by
    intro x hx
    exact (((contDiffAt_id : ContDiffAt ℝ 1 id x).norm ℝ hx).inv
      (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  let W_raw : Vec3 → Vec3 := fun x => (‖x‖ / ‖u_s (π_S x)‖) • u_s (π_S x)
  have hW_raw_C1 : ∀ {x : Vec3}, x ≠ 0 → ContDiffAt ℝ 1 W_raw x := by
    intro x hx
    have hmem := hπ_mem hx
    have hu_at : ContDiffAt ℝ 1 u_s (π_S x) :=
      hu_C1.contDiffAt (hO_open.mem_nhds (hS2_sub hmem))
    have hu_comp : ContDiffAt ℝ 1 (fun z => u_s (π_S z)) x :=
      hu_at.comp x (hπ_C1 hx)
    have hu_nz : u_s (π_S x) ≠ 0 := h_all (π_S x) hmem
    exact (((contDiffAt_id : ContDiffAt ℝ 1 id x).norm ℝ hx).div
      (hu_comp.norm ℝ hu_nz) (norm_ne_zero_iff.mpr hu_nz)).smul hu_comp
  have hW_raw_orth : ∀ {x : Vec3}, x ≠ 0 → inner ℝ x (W_raw x) = 0 := by
    intro x hx
    have hx_eq : x = ‖x‖ • π_S x := by
      dsimp [π_S]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    calc inner ℝ x (W_raw x)
        = inner ℝ (‖x‖ • π_S x) ((‖x‖ / ‖u_s (π_S x)‖) • u_s (π_S x)) := by
            nth_rw 1 [hx_eq]
      _ = ‖x‖ * ((‖x‖ / ‖u_s (π_S x)‖) * inner ℝ (π_S x) (u_s (π_S x))) := by
            rw [real_inner_smul_left, real_inner_smul_right]
      _ = 0 := by rw [hu_tan (π_S x) (hπ_mem hx), mul_zero, mul_zero]
  have hW_raw_norm : ∀ {x : Vec3}, x ≠ 0 → ‖W_raw x‖ = ‖x‖ := by
    intro x hx
    have hu_nz : ‖u_s (π_S x)‖ ≠ 0 := norm_ne_zero_iff.mpr (h_all (π_S x) (hπ_mem hx))
    dsimp [W_raw]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) (norm_nonneg _)),
      div_mul_cancel₀ _ hu_nz]
  let φ₀ : ContDiffBump (0 : Vec3) := ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩
  let W : Vec3 → Vec3 := fun x => (1 - φ₀ x) • W_raw x
  have hW_C1 : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx_ball : x ∈ ball (0 : Vec3) (1 / 3)
    · have hev : W =ᶠ[𝓝 x] fun _ => (0 : Vec3) := by
        filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy
        have h1 : φ₀ y = 1 := φ₀.one_of_mem_closedBall (ball_subset_closedBall hy)
        dsimp [W]
        rw [h1, sub_self, zero_smul]
      exact (contDiffAt_const (c := (0 : Vec3))).congr_of_eventuallyEq hev
    · have hx_ne : x ≠ 0 := by
        intro h0
        apply hx_ball
        rw [h0]
        exact mem_ball_self (by norm_num)
      have hφ_C1 : ContDiffAt ℝ 1 (fun z => 1 - φ₀ z) x :=
        contDiffAt_const.sub ((φ₀.contDiff (n := 1)).contDiffAt)
      exact hφ_C1.smul (hW_raw_C1 hx_ne)
  have hW_eq_raw : ∀ {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ → W x = W_raw x := by
    intro x hx
    have h0 : φ₀ x = 0 := φ₀.zero_of_le_dist (by simpa [dist_zero_right] using hx)
    dsimp [W]
    rw [h0, sub_zero, one_smul]
  have hW_orth : ∀ {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ → inner ℝ x (W x) = 0 := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [hW_eq_raw hx]
    exact hW_raw_orth hx_ne
  have hW_norm : ∀ {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ → ‖W x‖ = ‖x‖ := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [hW_eq_raw hx]
    exact hW_raw_norm hx_ne
  have hfderiv_cont : Continuous (fderiv ℝ W) :=
    hW_C1.continuous_fderiv one_ne_zero
  have hW_diff : Differentiable ℝ W := hW_C1.differentiable one_ne_zero
  rcases (isCompact_closedBall (0 : Vec3) 3).exists_bound_of_continuousOn
      hfderiv_cont.continuousOn with ⟨M, hM⟩
  let L_real : ℝ := max M 0
  let L : ℝ≥0 := ⟨L_real, le_max_right M 0⟩
  have hM_le : ∀ x ∈ closedBall (0 : Vec3) 3, ‖fderiv ℝ W x‖ ≤ (L : ℝ) := fun x hx =>
    le_trans (hM x hx) (le_max_left M 0)
  have hLip : LipschitzOnWith L W (closedBall (0 : Vec3) 3) := by
    refine (convex_closedBall (0 : Vec3) 3).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hW_diff x) (fun x hx => ?_)
    exact_mod_cast hM_le x hx
  have hLip_norm : ∀ {x y : Vec3}, x ∈ closedBall (0 : Vec3) 3 →
      y ∈ closedBall (0 : Vec3) 3 → ‖W x - W y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  let K_sh : Set Vec3 := closedBall (0 : Vec3) 2 ∩ (ball (0 : Vec3) 1)ᶜ
  have hK_mem_iff : ∀ {x : Vec3}, x ∈ K_sh ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
    intro x
    simp only [K_sh, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff,
      mem_ball_zero_iff, not_lt, and_comm]
  have hK_meas : MeasurableSet K_sh :=
    measurableSet_closedBall.inter measurableSet_ball.compl
  have hK_compact : IsCompact K_sh :=
    (isCompact_closedBall (0 : Vec3) 2).inter_right isOpen_ball.isClosed_compl
  have hK_sub_B3 : K_sh ⊆ closedBall (0 : Vec3) 3 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    linarith [(hK_mem_iff.mp hx).2]
  let V₀ : ℝ := volume.real K_sh
  have hV₀_pos : 0 < V₀ := by
    let e0 : Vec3 := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
    have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    let x₀ : Vec3 := (3 / 2 : ℝ) • e0
    have hx₀_norm : ‖x₀‖ = 3 / 2 := by
      dsimp [x₀]; rw [norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
    have hball_sub : ball x₀ (1 / 4) ⊆ K_sh := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      rw [hK_mem_iff]
      have h_up : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
      have h_lo : ‖x₀‖ ≤ ‖x - x₀‖ + ‖x‖ := by
        calc ‖x₀‖ = ‖(x₀ - x) + x‖ := by abel_nf
          _ ≤ ‖x₀ - x‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x - x₀‖ + ‖x‖ := by rw [norm_sub_rev]
      constructor <;> linarith
    have hpos_ball : 0 < volume (ball x₀ (1 / 4)) :=
      isOpen_ball.measure_pos volume (nonempty_ball.mpr (by norm_num))
    have hpos_K : 0 < volume K_sh := lt_of_lt_of_le hpos_ball (measure_mono hball_sub)
    have hlt_top : volume K_sh < ⊤ := hK_compact.measure_lt_top
    dsimp [V₀]
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos_K.ne' hlt_top.ne
  let F : ℝ → Vec3 → Vec3 := fun t x => x + t • W x
  have hF_norm : ∀ {t : ℝ} {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ →
      ‖F t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖F t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      dsimp [F]
      rw [norm_add_sq_real, real_inner_smul_right, hW_orth hx, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, hW_norm hx, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), sq_abs]
      ring
    have hnn : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (F t x), hnn, hsq]
  let B_det : ℝ := 3 * (L : ℝ) + 6 * (L : ℝ) ^ 2 + 6 * (L : ℝ) ^ 3 + 1
  have hB_pos : 0 < B_det := by
    have hL_nn : 0 ≤ (L : ℝ) := L.2
    positivity
  let δ : ℝ := min (1 / 10) (min (1 / (2 * ((L : ℝ) + 1))) (1 / (2 * B_det)))
  have hδ_pos : 0 < δ := by
    have hL_nn : 0 ≤ (L : ℝ) := L.2
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · positivity
    · positivity
  let g₁ : Vec3 → ℝ := fun x => clmDetCoeff1 (fderiv ℝ W x)
  let g₂ : Vec3 → ℝ := fun x => clmDetCoeff2 (fderiv ℝ W x)
  let g₃ : Vec3 → ℝ := fun x => clmDetCoeff3 (fderiv ℝ W x)
  have hmat_cont : ∀ i j : Fin 3, Continuous (fun x => clmMat3 (fderiv ℝ W x) i j) :=
    fun i j => (continuous_clmMat3_entry i j).comp hfderiv_cont
  have hg₁_cont : Continuous g₁ :=
    ((hmat_cont 0 0).add (hmat_cont 1 1)).add (hmat_cont 2 2)
  have hg₂_cont : Continuous g₂ :=
    (((hmat_cont 0 0).mul (hmat_cont 1 1)).sub ((hmat_cont 0 1).mul (hmat_cont 1 0))).add
      (((hmat_cont 0 0).mul (hmat_cont 2 2)).sub ((hmat_cont 0 2).mul (hmat_cont 2 0))) |>.add
      (((hmat_cont 1 1).mul (hmat_cont 2 2)).sub ((hmat_cont 1 2).mul (hmat_cont 2 1)))
  have hg₃_cont : Continuous g₃ :=
    (((((hmat_cont 0 0).mul (hmat_cont 1 1)).mul (hmat_cont 2 2)).sub
      (((hmat_cont 0 0).mul (hmat_cont 1 2)).mul (hmat_cont 2 1))).sub
      (((hmat_cont 0 1).mul (hmat_cont 1 0)).mul (hmat_cont 2 2)) |>.add
      (((hmat_cont 0 1).mul (hmat_cont 1 2)).mul (hmat_cont 2 0)) |>.add
      (((hmat_cont 0 2).mul (hmat_cont 1 0)).mul (hmat_cont 2 1))).sub
      (((hmat_cont 0 2).mul (hmat_cont 1 1)).mul (hmat_cont 2 0))
  have hint_1 : IntegrableOn (fun _ : Vec3 => (1 : ℝ)) K_sh volume :=
    continuous_const.continuousOn.integrableOn_compact hK_compact
  have hint_g₁ : IntegrableOn g₁ K_sh volume :=
    hg₁_cont.continuousOn.integrableOn_compact hK_compact
  have hint_g₂ : IntegrableOn g₂ K_sh volume :=
    hg₂_cont.continuousOn.integrableOn_compact hK_compact
  have hint_g₃ : IntegrableOn g₃ K_sh volume :=
    hg₃_cont.continuousOn.integrableOn_compact hK_compact
  let I₁ : ℝ := ∫ x in K_sh, g₁ x
  let I₂ : ℝ := ∫ x in K_sh, g₂ x
  let I₃ : ℝ := ∫ x in K_sh, g₃ x
  refine not_sqrt_one_add_sq_cubed_eq_cubic (c₀ := 1) (c₁ := I₁ / V₀)
    (c₂ := I₂ / V₀) (c₃ := I₃ / V₀) hδ_pos fun t ht => ?_
  have ht_10 : |t| < 1 / 10 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_L : |t| < 1 / (2 * ((L : ℝ) + 1)) :=
    lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_B : |t| < 1 / (2 * B_det) :=
    lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_nn : 0 ≤ (L : ℝ) := L.2
  have htL_half : |t| * (L : ℝ) ≤ 1 / 2 := by
    have h1 : |t| * (2 * ((L : ℝ) + 1)) < 1 :=
      (lt_div_iff₀ (by positivity)).mp ht_L
    nlinarith [abs_nonneg t]
  have hF_inj : InjOn (F t) K_sh := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hdiff : x₁ - x₂ = t • (W x₂ - W x₁) := by
      have h0 : (x₁ + t • W x₁) - (x₂ + t • W x₂) = 0 := sub_eq_zero.mpr hEq
      calc x₁ - x₂ = (x₁ + t • W x₁) - (x₂ + t • W x₂) + t • (W x₂ - W x₁) := by module
        _ = t • (W x₂ - W x₁) := by rw [h0, zero_add]
    have hnorm_le : ‖x₁ - x₂‖ ≤ (1 / 2) * ‖x₁ - x₂‖ := by
      calc ‖x₁ - x₂‖ = ‖t • (W x₂ - W x₁)‖ := by rw [hdiff]
        _ = |t| * ‖W x₂ - W x₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ((L : ℝ) * ‖x₂ - x₁‖) :=
            mul_le_mul_of_nonneg_left
              (hLip_norm (hK_sub_B3 hx₂) (hK_sub_B3 hx₁)) (abs_nonneg t)
        _ = (|t| * (L : ℝ)) * ‖x₁ - x₂‖ := by rw [norm_sub_rev]; ring
        _ ≤ (1 / 2) * ‖x₁ - x₂‖ :=
            mul_le_mul_of_nonneg_right htL_half (norm_nonneg _)
    have hzero : ‖x₁ - x₂‖ = 0 := by linarith [norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  let r_t : ℝ := Real.sqrt (1 + t ^ 2)
  have hr_ge1 : 1 ≤ r_t := by
    dsimp [r_t]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hr_pos : 0 < r_t := lt_of_lt_of_le one_pos hr_ge1
  have hr_le : r_t ≤ 11 / 10 := by
    dsimp [r_t]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have htsq : t ^ 2 < 1 / 100 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    linarith
  have hF_img : F t '' K_sh = r_t • K_sh := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases hK_mem_iff.mp hx with ⟨hx1, hx2⟩
      refine ⟨r_t⁻¹ • F t x, ?_, smul_inv_smul₀ hr_pos.ne' (F t x)⟩
      rw [hK_mem_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
        hF_norm (by linarith : (2 / 3 : ℝ) ≤ ‖x‖)]
      change 1 ≤ r_t⁻¹ * (r_t * ‖x‖) ∧ r_t⁻¹ * (r_t * ‖x‖) ≤ 2
      rw [inv_mul_cancel_left₀ hr_pos.ne']
      exact ⟨hx1, hx2⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases hK_mem_iff.mp hz with ⟨hz1, hz2⟩
      let y : Vec3 := r_t • z
      have hy_norm : ‖y‖ = r_t * ‖z‖ := by
        dsimp [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hy_lo : 1 ≤ ‖y‖ := by
        rw [hy_norm]; nlinarith
      have hy_hi : ‖y‖ ≤ 11 / 5 := by
        rw [hy_norm]; nlinarith
      let S_aux : Set Vec3 := closedBall (0 : Vec3) 3 ∩ (ball (0 : Vec3) (2 / 3))ᶜ
      have hS_closed : IsClosed S_aux :=
        isClosed_closedBall.inter isOpen_ball.isClosed_compl
      have hS_mem : ∀ {w : Vec3}, w ∈ S_aux ↔ (2 / 3 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ 3 := by
        intro w
        simp only [S_aux, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff,
          mem_ball_zero_iff, not_lt, and_comm]
      let Φ : Vec3 → Vec3 := fun w => y - t • W w
      have hΦ_maps : ∀ {w : Vec3}, w ∈ S_aux → Φ w ∈ S_aux := by
        intro w hw
        rcases hS_mem.mp hw with ⟨hw_lo, hw_hi⟩
        rw [hS_mem]
        have htw : ‖t • W w‖ ≤ 3 / 10 := by
          rw [norm_smul, Real.norm_eq_abs, hW_norm hw_lo]
          nlinarith [abs_nonneg t, norm_nonneg w]
        have h1 : ‖y - t • W w‖ ≤ ‖y‖ + ‖t • W w‖ := norm_sub_le y (t • W w)
        have h2 : ‖y‖ ≤ ‖y - t • W w‖ + ‖t • W w‖ := by
          calc ‖y‖ = ‖(y - t • W w) + t • W w‖ := by abel_nf
            _ ≤ ‖y - t • W w‖ + ‖t • W w‖ := norm_add_le _ _
        dsimp [Φ]
        constructor <;> linarith
      have hΦ_lip : ∀ {w₁ w₂ : Vec3}, w₁ ∈ S_aux → w₂ ∈ S_aux →
          dist (Φ w₁) (Φ w₂) ≤ (1 / 2) * dist w₁ w₂ := by
        intro w₁ w₂ hw₁ hw₂
        have hB₁ : w₁ ∈ closedBall (0 : Vec3) 3 := by
          rw [mem_closedBall_zero_iff]; exact (hS_mem.mp hw₁).2
        have hB₂ : w₂ ∈ closedBall (0 : Vec3) 3 := by
          rw [mem_closedBall_zero_iff]; exact (hS_mem.mp hw₂).2
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : Φ w₁ - Φ w₂ = t • (W w₂ - W w₁) := by dsimp [Φ]; module
        calc ‖Φ w₁ - Φ w₂‖ = |t| * ‖W w₂ - W w₁‖ := by
              rw [hsub, norm_smul, Real.norm_eq_abs]
          _ ≤ |t| * ((L : ℝ) * ‖w₂ - w₁‖) :=
              mul_le_mul_of_nonneg_left (hLip_norm hB₂ hB₁) (abs_nonneg t)
          _ = (|t| * (L : ℝ)) * ‖w₁ - w₂‖ := by rw [norm_sub_rev]; ring
          _ ≤ (1 / 2) * ‖w₁ - w₂‖ :=
              mul_le_mul_of_nonneg_right htL_half (norm_nonneg _)
      let seq : ℕ → Vec3 := fun n => Nat.rec z (fun _ acc => Φ acc) n
      have hz_S : z ∈ S_aux := hS_mem.mpr ⟨by linarith, by linarith⟩
      have hseq_S : ∀ n : ℕ, seq n ∈ S_aux := by
        intro n
        induction n with
        | zero => exact hz_S
        | succ n ih => exact hΦ_maps ih
      have hstep : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤
          dist (seq 0) (seq 1) * (1 / 2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 : dist (seq (n + 1)) (seq (n + 2)) ≤ (1 / 2) * dist (seq n) (seq (n + 1)) :=
            hΦ_lip (hseq_S n) (hseq_S (n + 1))
          calc dist (seq (n + 1)) (seq (n + 2))
              ≤ (1 / 2) * (dist (seq 0) (seq 1) * (1 / 2 : ℝ) ^ n) :=
                le_trans h1 (mul_le_mul_of_nonneg_left ih (by norm_num))
            _ = dist (seq 0) (seq 1) * (1 / 2 : ℝ) ^ (n + 1) := by ring
      have hcauchy : CauchySeq seq :=
        cauchySeq_of_le_geometric (1 / 2) (dist (seq 0) (seq 1)) (by norm_num) hstep
      rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x_star, hx_tendsto⟩
      have hx_S : x_star ∈ S_aux :=
        hS_closed.mem_of_tendsto hx_tendsto (Eventually.of_forall hseq_S)
      have hΦ_cont : Continuous Φ :=
        continuous_const.sub (hW_diff.continuous.const_smul t)
      have hx_succ : Tendsto (fun n => seq (n + 1)) atTop (𝓝 x_star) :=
        (tendsto_add_atTop_iff_nat 1).mpr hx_tendsto
      have hx_Φ : Tendsto (fun n => seq (n + 1)) atTop (𝓝 (Φ x_star)) :=
        (hΦ_cont.tendsto x_star).comp hx_tendsto
      have hfix : x_star = Φ x_star := tendsto_nhds_unique hx_succ hx_Φ
      have hFx_eq : F t x_star = y := by
        dsimp [F, Φ] at hfix ⊢
        calc x_star + t • W x_star = (y - t • W x_star) + t • W x_star := by
              nth_rw 1 [hfix]
          _ = y := sub_add_cancel y _
      have hx_norm_eq : ‖x_star‖ = ‖z‖ := by
        have h1 : ‖F t x_star‖ = r_t * ‖x_star‖ := hF_norm (hS_mem.mp hx_S).1
        rw [hFx_eq, hy_norm] at h1
        exact mul_left_cancel₀ hr_pos.ne' h1.symm
      have hx_K : x_star ∈ K_sh := by
        rw [hK_mem_iff, hx_norm_eq]
        exact ⟨hz1, hz2⟩
      exact ⟨x_star, hx_K, hFx_eq⟩
  let F' : Vec3 → Vec3 →L[ℝ] Vec3 := fun x => ContinuousLinearMap.id ℝ Vec3 + t • fderiv ℝ W x
  have hF_fderiv : ∀ x ∈ K_sh, HasFDerivWithinAt (F t) (F' x) K_sh x := by
    intro x _
    exact (hasFDerivAt_id x |>.add ((hW_diff x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have hdet_eq : ∀ x ∈ K_sh, |(F' x).det| =
      1 + g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3 := by
    intro x hx
    have hpoly_x : (F' x).det = 1 + g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3 :=
      det_id_add_smul_vec3 (fderiv ℝ W x) t
    have hA_le : ‖fderiv ℝ W x‖ ≤ (L : ℝ) := hM_le x (hK_sub_B3 hx)
    have hm_le : ∀ i j : Fin 3, |clmMat3 (fderiv ℝ W x) i j| ≤ (L : ℝ) :=
      fun i j => le_trans (abs_clmMat3_entry_le (fderiv ℝ W x) i j) hA_le
    have hg1_le : |g₁ x| ≤ 3 * (L : ℝ) := by
      dsimp [g₁, clmDetCoeff1]
      have h01 := abs_add_le (clmMat3 (fderiv ℝ W x) 0 0) (clmMat3 (fderiv ℝ W x) 1 1)
      have h012 := abs_add_le (clmMat3 (fderiv ℝ W x) 0 0 + clmMat3 (fderiv ℝ W x) 1 1)
        (clmMat3 (fderiv ℝ W x) 2 2)
      linarith [hm_le 0 0, hm_le 1 1, hm_le 2 2]
    have hprod2 : ∀ i₁ j₁ i₂ j₂ : Fin 3,
        |clmMat3 (fderiv ℝ W x) i₁ j₁ * clmMat3 (fderiv ℝ W x) i₂ j₂| ≤ (L : ℝ) ^ 2 := by
      intro i₁ j₁ i₂ j₂
      rw [abs_mul, sq]
      exact mul_le_mul (hm_le i₁ j₁) (hm_le i₂ j₂) (abs_nonneg _) hL_nn
    have hg2_le : |g₂ x| ≤ 6 * (L : ℝ) ^ 2 := by
      dsimp [g₂, clmDetCoeff2]
      have hsub2 : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
        simpa [sub_eq_add_neg] using abs_add_le a (-b)
      have ha := le_trans (hsub2 _ _) (add_le_add (hprod2 0 0 1 1) (hprod2 0 1 1 0))
      have hb := le_trans (hsub2 _ _) (add_le_add (hprod2 0 0 2 2) (hprod2 0 2 2 0))
      have hc := le_trans (hsub2 _ _) (add_le_add (hprod2 1 1 2 2) (hprod2 1 2 2 1))
      have hab := le_trans (abs_add_le _ _) (add_le_add ha hb)
      have habc := le_trans (abs_add_le _ _) (add_le_add hab hc)
      linarith
    have hprod3 : ∀ i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3,
        |clmMat3 (fderiv ℝ W x) i₁ j₁ * clmMat3 (fderiv ℝ W x) i₂ j₂ *
          clmMat3 (fderiv ℝ W x) i₃ j₃| ≤ (L : ℝ) ^ 3 := by
      intro i₁ j₁ i₂ j₂ i₃ j₃
      rw [abs_mul]
      calc |clmMat3 (fderiv ℝ W x) i₁ j₁ * clmMat3 (fderiv ℝ W x) i₂ j₂| *
              |clmMat3 (fderiv ℝ W x) i₃ j₃|
          ≤ (L : ℝ) ^ 2 * (L : ℝ) :=
            mul_le_mul (hprod2 i₁ j₁ i₂ j₂) (hm_le i₃ j₃) (abs_nonneg _) (sq_nonneg _)
        _ = (L : ℝ) ^ 3 := by ring
    have hg3_le : |g₃ x| ≤ 6 * (L : ℝ) ^ 3 := by
      dsimp [g₃, clmDetCoeff3]
      have hsub2 : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
        simpa [sub_eq_add_neg] using abs_add_le a (-b)
      have t1 := hprod3 0 0 1 1 2 2
      have t2 := hprod3 0 0 1 2 2 1
      have t3 := hprod3 0 1 1 0 2 2
      have t4 := hprod3 0 1 1 2 2 0
      have t5 := hprod3 0 2 1 0 2 1
      have t6 := hprod3 0 2 1 1 2 0
      have s1 := le_trans (hsub2 _ _) (add_le_add t1 t2)
      have s2 := le_trans (hsub2 _ _) (add_le_add s1 t3)
      have s3 := le_trans (abs_add_le _ _) (add_le_add s2 t4)
      have s4 := le_trans (abs_add_le _ _) (add_le_add s3 t5)
      have s5 := le_trans (hsub2 _ _) (add_le_add s4 t6)
      linarith
    have ht1 : |t| ≤ 1 := by linarith
    have ht2 : |t ^ 2| ≤ |t| := by
      rw [abs_pow]
      nlinarith [abs_nonneg t]
    have ht3 : |t ^ 3| ≤ |t| := by
      rw [abs_pow]
      have h2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
        _ ≤ |t| * 1 := mul_le_mul h2 ht1 (abs_nonneg t) (abs_nonneg t)
        _ = |t| := mul_one _
    have hrem : |g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3| < 1 / 2 := by
      have h1 : |g₁ x * t| ≤ 3 * (L : ℝ) * |t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg1_le (abs_nonneg t)
      have h2 : |g₂ x * t ^ 2| ≤ 6 * (L : ℝ) ^ 2 * |t| := by
        rw [abs_mul]
        exact mul_le_mul hg2_le ht2 (abs_nonneg _) (by positivity)
      have h3 : |g₃ x * t ^ 3| ≤ 6 * (L : ℝ) ^ 3 * |t| := by
        rw [abs_mul]
        exact mul_le_mul hg3_le ht3 (abs_nonneg _) (by positivity)
      have hsum : |g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3| ≤ B_det * |t| := by
        have ha := le_trans (abs_add_le _ _) (add_le_add h1 h2)
        have hb := le_trans (abs_add_le _ _) (add_le_add ha h3)
        dsimp [B_det]
        nlinarith [abs_nonneg t]
      have hBt : B_det * |t| < 1 / 2 := by
        have h' : |t| * (2 * B_det) < 1 := (lt_div_iff₀ (by positivity)).mp ht_B
        linarith
      exact lt_of_le_of_lt hsum hBt
    have hpos : 0 ≤ 1 + g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3 := by
      linarith [(abs_lt.mp hrem).1]
    rw [hpoly_x, abs_of_nonneg hpos]
  have hint_jac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hK_meas hF_fderiv hF_inj (fun _ : Vec3 => (1 : ℝ))
  rw [hF_img, MeasureTheory.setIntegral_one_eq_measureReal] at hint_jac
  have hvol_smul : volume.real (r_t • K_sh) = r_t ^ 3 * V₀ := by
    have hfinrank : Module.finrank ℝ Vec3 = 3 := by
      simp [Vec3]
    rw [measureReal_def, MeasureTheory.Measure.addHaar_smul_of_nonneg volume hr_pos.le K_sh,
      hfinrank, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le 3)]
    rfl
  rw [hvol_smul] at hint_jac
  have hrhs : (∫ x in K_sh, |(F' x).det| • (1 : ℝ)) =
      V₀ + I₁ * t + I₂ * t ^ 2 + I₃ * t ^ 3 := by
    have hcongr : EqOn (fun x => |(F' x).det| • (1 : ℝ))
        (fun x => (1 : ℝ) + t * g₁ x + t ^ 2 * g₂ x + t ^ 3 * g₃ x) K_sh := by
      intro x hx
      dsimp only
      rw [smul_eq_mul, mul_one, hdet_eq x hx]
      ring
    rw [setIntegral_congr_fun hK_meas hcongr]
    have hi12 : IntegrableOn (fun x => (1 : ℝ) + t * g₁ x) K_sh volume :=
      hint_1.add (hint_g₁.const_mul t)
    have hi123 : IntegrableOn (fun x => ((1 : ℝ) + t * g₁ x) + t ^ 2 * g₂ x) K_sh volume :=
      hi12.add (hint_g₂.const_mul (t ^ 2))
    rw [integral_add hi123 (hint_g₃.const_mul (t ^ 3)),
      integral_add hi12 (hint_g₂.const_mul (t ^ 2)),
      integral_add hint_1 (hint_g₁.const_mul t),
      MeasureTheory.setIntegral_one_eq_measureReal,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    dsimp [V₀, I₁, I₂, I₃]
    ring
  rw [hrhs] at hint_jac
  have hV₀_ne : V₀ ≠ 0 := hV₀_pos.ne'
  dsimp [r_t] at hint_jac
  calc (Real.sqrt (1 + t ^ 2)) ^ 3
      = (V₀ + I₁ * t + I₂ * t ^ 2 + I₃ * t ^ 3) / V₀ := by
          rw [← hint_jac, mul_div_cancel_right₀ _ hV₀_ne]
    _ = 1 + I₁ / V₀ * t + I₂ / V₀ * t ^ 2 + I₃ / V₀ * t ^ 3 := by
          field_simp [hV₀_ne]

/-! ### Part 4: 1D Pure-Vacuum Near-Horizon ODE Classification (`0 sorry`) -/

/-- Derivative of a quadratic polynomial `s ↦ a + b * s + c * s ^ 2` (`0 sorry`). -/
private lemma hasDerivAt_quad (a b c y : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * y) y := by
  have hp_id : HasDerivAt (fun s : ℝ => b * s) (b * 1) y :=
    (hasDerivAt_id y).const_mul b
  have hp1 : HasDerivAt (fun s : ℝ => a + b * s) (0 + b * 1) y :=
    (hasDerivAt_const y a).add hp_id
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * y ^ (2 - 1)) y :=
    hasDerivAt_pow 2 y
  have hp2 : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * ((2 : ℕ) * y ^ (2 - 1))) y :=
    hsq.const_mul c
  convert hp1.add hp2 using 1
  push_cast
  ring

/-- Derivative of an affine-linear polynomial `s ↦ a + b * s` (`0 sorry`). -/
private lemma hasDerivAt_lin (a b y : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b y := by
  have h := hasDerivAt_quad a b 0 y
  have hfun : (fun s : ℝ => a + b * s + 0 * s ^ 2) = fun s : ℝ => a + b * s := by
    ext s; ring
  have hval : b + 2 * 0 * y = b := by ring
  rwa [hfun, hval] at h

/-- Continuous functions on `Icc (-1, 1)` that agree on `Ioo (-1, 1)` agree on `Icc (-1, 1)`. -/
private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (heq : EqOn f g (Ioo (-1 : ℝ) 1)) :
    EqOn f g (Icc (-1 : ℝ) 1) := by
  have hClosed : IsClosed {y : Icc (-1 : ℝ) 1 | f (y : ℝ) = g (y : ℝ)} :=
    isClosed_eq hf.domRestrict hg.domRestrict
  let U_sub : Set (Icc (-1 : ℝ) 1) := Subtype.val ⁻¹' Ioo (-1 : ℝ) 1
  have hU_sub : U_sub ⊆ {y : Icc (-1 : ℝ) 1 | f (y : ℝ) = g (y : ℝ)} :=
    fun y hy => heq hy
  have hcl_sub := hClosed.closure_subset_iff.mpr hU_sub
  intro y hy
  change (⟨y, hy⟩ : Icc (-1 : ℝ) 1) ∈ {z : Icc (-1 : ℝ) 1 | f (z : ℝ) = g (z : ℝ)}
  refine hcl_sub (mem_closure_iff_nhds.mpr fun V hV => ?_)
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let y' : ℝ := if (y : ℝ) ≤ 0 then y + δ else y - δ
  have hy'_Ioo : y' ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [y']
    split_ifs with hle
    · exact ⟨by linarith [hy.1], by linarith [min_le_right (ε / 2) (1 / 2)]⟩
    · exact ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith [hy.2]⟩
  have hdist : dist (⟨y', Ioo_subset_Icc_self hy'_Ioo⟩ : Icc (-1 : ℝ) 1) ⟨y, hy⟩ < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [y']
    split_ifs with hle
    · rw [add_sub_cancel_left, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨⟨y', Ioo_subset_Icc_self hy'_Ioo⟩, hball hdist, hy'_Ioo⟩

/-- Any scalar function on `Ioo (-1, 1)` with vanishing derivative everywhere on `Ioo (-1, 1)`
equals its value at `0` on `Ioo (-1, 1)` (`0 sorry`). -/
private lemma eq_at_zero_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ}
    (hdf : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 y) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, f y = f 0 := by
  have hdiff : DifferentiableOn ℝ f (Ioo (-1 : ℝ) 1) :=
    fun y hy => (hdf y hy).differentiableAt.differentiableWithinAt
  have hfderiv0 : ∀ y ∈ Ioo (-1 : ℝ) 1, fderivWithin ℝ f (Ioo (-1 : ℝ) 1) y = 0 := by
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_Ioo hy]
    ext
    rw [(hdf y hy).hasFDerivAt.fderiv]
    simp
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  intro y hy
  exact (convex_Ioo (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv0 hy h0

/-- Any continuous function on `Icc (-1, 1)` whose 3rd derivative vanishes on `Ioo (-1, 1)` is a
quadratic polynomial `A₀ + A₁ y + A₂ y²` on all of `Icc (-1, 1)` (`0 sorry`). -/
private lemma eq_quadratic_on_Icc_of_third_deriv_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hf_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ f y)
    (hf_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv f) y)
    (hf_d3 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (deriv f)) 0 y) :
    let A₀ := f 0
    let A₁ := deriv f 0
    let A₂ := deriv (deriv f) 0 / 2
    ∀ y ∈ Icc (-1 : ℝ) 1, f y = A₀ + A₁ * y + A₂ * y ^ 2 := by
  intro A₀ A₁ A₂
  have hd2_const : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv (deriv f) y = 2 * A₂ := by
    intro y hy
    rw [eq_at_zero_of_hasDerivAt_zero_Ioo hf_d3 y hy]
    dsimp [A₂]; ring
  have hd1_lin : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv f y = A₁ + 2 * A₂ * y := by
    have hg : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => deriv f s - 2 * A₂ * s) 0 y := by
      intro y hy
      have h1 : HasDerivAt (deriv f) (2 * A₂) y := by
        rw [← hd2_const y hy]; exact (hf_d2 y hy).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 2 * A₂ * s) (2 * A₂) y := by
        have h := hasDerivAt_lin 0 (2 * A₂) y
        have hfun : (fun s : ℝ => 0 + 2 * A₂ * s) = fun s : ℝ => 2 * A₂ * s := by ext s; ring
        rwa [hfun] at h
      have hsub : HasDerivAt (fun s => deriv f s - 2 * A₂ * s) (2 * A₂ - 2 * A₂) y := h1.sub h2
      rwa [sub_self] at hsub
    intro y hy
    have h0 := eq_at_zero_of_hasDerivAt_zero_Ioo hg y hy
    dsimp [A₁] at h0 ⊢
    linarith
  have hf_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, f y = A₀ + A₁ * y + A₂ * y ^ 2 := by
    have hg : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => f s - (A₀ + A₁ * s + A₂ * s ^ 2)) 0 y := by
      intro y hy
      have h1 : HasDerivAt f (A₁ + 2 * A₂ * y) y := by
        rw [← hd1_lin y hy]; exact (hf_d1 y hy).hasDerivAt
      have hpoly : HasDerivAt (fun s : ℝ => A₀ + A₁ * s + A₂ * s ^ 2) (A₁ + 2 * A₂ * y) y :=
        hasDerivAt_quad A₀ A₁ A₂ y
      have hsub : HasDerivAt (fun s => f s - (A₀ + A₁ * s + A₂ * s ^ 2))
          ((A₁ + 2 * A₂ * y) - (A₁ + 2 * A₂ * y)) y := h1.sub hpoly
      rwa [sub_self] at hsub
    intro y hy
    have h0 := eq_at_zero_of_hasDerivAt_zero_Ioo hg y hy
    dsimp [A₀] at h0 ⊢
    linarith
  let Q : ℝ → ℝ := fun y => A₀ + A₁ * y + A₂ * y ^ 2
  have hQ_cont : ContinuousOn Q (Icc (-1 : ℝ) 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2)) |>.continuousOn
  exact eqOn_Icc_of_eqOn_Ioo hf_cont hQ_cont (fun y hy => hf_Ioo y hy)

/-- Integrating-factor reduction (`Γ(y) = exp(-∫_0^y h_y)`) for the 1D near-horizon pure-vacuum
ODE system: proves `Γ(y) = 1 + A₁ y + A₂ y²` on `[-1, 1]` with constant `k² = 4 A₂ - A₁²` (`0 sorry`). -/
private lemma near_horizon_integrating_factor_quadratic
    {P h_y h_φ : ℝ → ℝ}
    (hhy_cont : ContinuousOn h_y (Icc (-1 : ℝ) 1))
    (hP_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ P y)
    (hhy_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_y y)
    (hhy_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv h_y) y)
    (hhφ_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_φ y)
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (heq_yφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y = 0)
    (heq_yy : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2) * (h_y y) ^ 2 = 0)
    (heq_φφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(1 / 2) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2) * (h_φ y) ^ 2 = 0) :
    ∃ A₁ A₂ k : ℝ,
      k ^ 2 = 4 * A₂ - A₁ ^ 2 ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, 0 < 1 + A₁ * y + A₂ * y ^ 2) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1,
        -(A₁ + 2 * A₂ * y) = h_y y * (1 + A₁ * y + A₂ * y ^ 2)) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1,
        (1 + A₁ * y + A₂ * y ^ 2) * h_φ y = k * P y) := by
  let h_ext : ℝ → ℝ := (Icc (-1 : ℝ) 1).domRestrict h_y ∘ clampOdeUnitIcc
  have hh_ext_cont : Continuous h_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hhy_cont).comp continuous_clampOdeUnitIcc
  have hh_ext_eq : ∀ s ∈ Icc (-1 : ℝ) 1, h_ext s = h_y s := by
    intro s hs
    dsimp [h_ext]
    rw [clampOdeUnitIcc_eq_of_mem hs]
  let H_prim : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, h_ext s
  have hH_cont : Continuous H_prim := by
    have hderiv_all : ∀ y : ℝ, HasDerivAt H_prim (h_ext y) y := fun y =>
      intervalIntegral.integral_hasDerivAt_right (hh_ext_cont.intervalIntegrable 0 y)
        (hh_ext_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hh_ext_cont.continuousAt
    exact Differentiable.continuous fun y => (hderiv_all y).differentiableAt
  have hH_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt H_prim (h_y y) y := by
    intro y hy
    have hd := intervalIntegral.integral_hasDerivAt_right (hh_ext_cont.intervalIntegrable 0 y)
      (hh_ext_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hh_ext_cont.continuousAt
    rwa [hh_ext_eq y (Ioo_subset_Icc_self hy)] at hd
  let Γ : ℝ → ℝ := fun y => Real.exp (-H_prim y)
  have hΓ_cont : ContinuousOn Γ (Icc (-1 : ℝ) 1) :=
    (Real.continuous_exp.comp hH_cont.neg).continuousOn
  have hΓ_pos : ∀ y : ℝ, 0 < Γ y := fun y => Real.exp_pos _
  have hΓ_0 : Γ 0 = 1 := by
    dsimp [Γ, H_prim]; rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  have hΓ_d1_has : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt Γ (-h_y y * Γ y) y := by
    intro y hy
    have h1 := ((hH_deriv y hy).neg).exp
    convert h1 using 1
    dsimp [Γ]; ring
  have hΓ_d1_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv Γ y = -h_y y * Γ y :=
    fun y hy => (hΓ_d1_has y hy).deriv
  have hΓ_d2_has : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv Γ) ((-deriv h_y y + (h_y y) ^ 2) * Γ y) y := by
    intro y hy
    have hev : deriv Γ =ᶠ[𝓝 y] fun s => -h_y s * Γ s := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hΓ_d1_eq s hs
    have hd_prod : HasDerivAt (fun s => -h_y s * Γ s)
        (-deriv h_y y * Γ y + -h_y y * (-h_y y * Γ y)) y :=
      (hhy_d1 y hy).hasDerivAt.neg.mul (hΓ_d1_has y hy)
    have hval : -deriv h_y y * Γ y + -h_y y * (-h_y y * Γ y) =
        (-deriv h_y y + (h_y y) ^ 2) * Γ y := by ring
    rw [hval] at hd_prod
    exact hd_prod.congr_of_eventuallyEq hev
  have hΓ_d2_eq : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv (deriv Γ) y = (-deriv h_y y + (h_y y) ^ 2) * Γ y :=
    fun y hy => (hΓ_d2_has y hy).deriv
  let Q_rot : ℝ → ℝ := fun y => Γ y * h_φ y / P y
  have hQ_deriv0 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt Q_rot 0 y := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have hd_num : HasDerivAt (fun s => Γ s * h_φ s)
        ((-h_y y * Γ y) * h_φ y + Γ y * deriv h_φ y) y :=
      (hΓ_d1_has y hy).mul (hhφ_d1 y hy).hasDerivAt
    have hd_div := hd_num.div (hP_d1 y hy).hasDerivAt hPy
    have hyφ := heq_yφ y hy
    have hval : (((-h_y y * Γ y) * h_φ y + Γ y * deriv h_φ y) * P y -
        (Γ y * h_φ y) * deriv P y) / (P y) ^ 2 = 0 := by
      have hnum : ((-h_y y * Γ y) * h_φ y + Γ y * deriv h_φ y) * P y -
          (Γ y * h_φ y) * deriv P y =
          Γ y * P y * (deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y) := by
        field_simp [hPy]; ring
      rw [hnum, hyφ, mul_zero, zero_div]
    rwa [hval] at hd_div
  let k : ℝ := Q_rot 0
  have hΓ_hφ : ∀ y ∈ Ioo (-1 : ℝ) 1, Γ y * h_φ y = k * P y := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have h1 : Q_rot y = k := eq_at_zero_of_hasDerivAt_zero_Ioo hQ_deriv0 y hy
    dsimp [Q_rot] at h1
    exact (div_eq_iff hPy).mp h1
  have hΓ_quad_ode : ∀ y ∈ Ioo (-1 : ℝ) 1,
      2 * Γ y * deriv (deriv Γ) y - (deriv Γ y) ^ 2 = k ^ 2 := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have hΓy : Γ y ≠ 0 := (hΓ_pos y).ne'
    have hyy := heq_yy y hy
    have hφφ := heq_φφ y hy
    have hhφ_eq : h_φ y = k * P y / Γ y := by
      rw [eq_div_iff hΓy, mul_comm]; exact hΓ_hφ y hy
    rw [hΓ_d2_eq y hy, hΓ_d1_eq y hy]
    have hcomb : deriv h_y y - (1 / 2) * (h_y y) ^ 2 + (1 / 2) * (h_φ y / P y) ^ 2 = 0 := by
      have h1 : -(deriv (deriv P) y) / (2 * P y) + (deriv P y / (2 * P y)) * h_y y =
          (1 / 2) * (h_φ y / P y) ^ 2 := by
        have h2 : -(1 / 2) * P y * deriv (deriv P) y + (P y * deriv P y / 2) * h_y y =
            (1 / 2) * (h_φ y) ^ 2 := by linarith [hφφ]
        field_simp [hPy] at h2 ⊢
        linarith
      linarith [hyy, h1]
    have hk_ratio : h_φ y / P y = k / Γ y := by
      rw [hhφ_eq]; field_simp [hPy, hΓy]
    rw [hk_ratio] at hcomb
    have hmul_Γ : (-2 * deriv h_y y + (h_y y) ^ 2) * (Γ y) ^ 2 = k ^ 2 := by
      have h2 := congr_arg (fun z => -2 * (Γ y) ^ 2 * z) hcomb
      field_simp [hΓy] at h2
      linarith
    calc 2 * Γ y * ((-deriv h_y y + (h_y y) ^ 2) * Γ y) - (-h_y y * Γ y) ^ 2
        = (-2 * deriv h_y y + (h_y y) ^ 2) * (Γ y) ^ 2 := by ring
      _ = k ^ 2 := hmul_Γ
  have hΓ_d3_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (deriv Γ)) 0 y := by
    intro y hy
    have hΓy : Γ y ≠ 0 := (hΓ_pos y).ne'
    have hdd_diff : DifferentiableAt ℝ (deriv (deriv Γ)) y := by
      have hev : deriv (deriv Γ) =ᶠ[𝓝 y]
          fun s => (-deriv h_y s + (h_y s) ^ 2) * Γ s := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
        exact hΓ_d2_eq s hs
      have hd_rhs : DifferentiableAt ℝ (fun s => (-deriv h_y s + (h_y s) ^ 2) * Γ s) y :=
        (((hhy_d2 y hy).neg).add ((hhy_d1 y hy).pow 2)).mul (hΓ_d1_has y hy).differentiableAt
      exact hd_rhs.congr_of_eventuallyEq hev
    have hev_const : (fun s => 2 * Γ s * deriv (deriv Γ) s - (deriv Γ s) ^ 2) =ᶠ[𝓝 y]
        fun _ => k ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hΓ_quad_ode s hs
    have hd_lhs : HasDerivAt (fun s => 2 * Γ s * deriv (deriv Γ) s - (deriv Γ s) ^ 2)
        (2 * Γ y * deriv (deriv (deriv Γ)) y) y := by
      have hd1 : HasDerivAt (fun s => 2 * Γ s) (2 * deriv Γ y) y := by
        have h := (hΓ_d1_has y hy).const_mul 2
        rw [← hΓ_d1_eq y hy] at h; exact h
      have hd2 : HasDerivAt (fun s => (deriv Γ s) ^ 2) (2 * deriv Γ y * deriv (deriv Γ) y) y := by
        have h := ((hΓ_d2_has y hy).pow 2)
        rw [← hΓ_d2_eq y hy] at h
        convert h using 1; ring
      have hd_p := (hd1.mul hdd_diff.hasDerivAt).sub hd2
      convert hd_p using 1; ring
    have hd_rhs : HasDerivAt (fun _ : ℝ => k ^ 2) 0 y := hasDerivAt_const y (k ^ 2)
    have heq0 : 2 * Γ y * deriv (deriv (deriv Γ)) y = 0 :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_const)
    have hd3_eq0 : deriv (deriv (deriv Γ)) y = 0 := by
      have h2Γ : 2 * Γ y ≠ 0 := mul_ne_zero two_ne_zero hΓy
      exact (mul_eq_zero.mp heq0).resolve_left h2Γ
    rw [← hd3_eq0]
    exact hdd_diff.hasDerivAt
  let A₁ : ℝ := deriv Γ 0
  let A₂ : ℝ := deriv (deriv Γ) 0 / 2
  have hΓ_poly : ∀ y ∈ Icc (-1 : ℝ) 1, Γ y = 1 + A₁ * y + A₂ * y ^ 2 := by
    have hq := eq_quadratic_on_Icc_of_third_deriv_zero hΓ_cont
      (fun y hy => (hΓ_d1_has y hy).differentiableAt)
      (fun y hy => (hΓ_d2_has y hy).differentiableAt)
      hΓ_d3_zero
    intro y hy
    have h := hq y hy
    rwa [hΓ_0] at h
  have hk_sq : k ^ 2 = 4 * A₂ - A₁ ^ 2 := by
    have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h0 := hΓ_quad_ode 0 h0_in
    rw [hΓ_0] at h0
    dsimp [A₁, A₂]
    linarith
  refine ⟨A₁, A₂, k, hk_sq, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hΓ_poly y hy]
    exact hΓ_pos y
  · intro y hy
    have hev1 : Γ =ᶠ[𝓝 y] fun s => 1 + A₁ * s + A₂ * s ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hΓ_poly s (Ioo_subset_Icc_self hs)
    have hd1_y : deriv Γ y = A₁ + 2 * A₂ * y :=
      ((hasDerivAt_quad 1 A₁ A₂ y).congr_of_eventuallyEq hev1).deriv
    have h1 := hΓ_d1_eq y hy
    rw [hd1_y, hΓ_poly y (Ioo_subset_Icc_self hy)] at h1
    linarith
  · intro y hy
    rw [← hΓ_poly y (Ioo_subset_Icc_self hy)]
    exact hΓ_hφ y hy

/-- **1D Pure-Vacuum Axisymmetric Degenerate Horizon ODE Uniqueness (`0 sorry`)**:
Any smooth axisymmetric 2-sphere horizon geometry `γ_0 = R_0² (dy² / P(y) + P(y) dφ²)` with regular
poles (`P(±1) = 0`, `P'(-1) = 2`, `P'(1) = -2`, `P > 0` on `(-1, 1)`) and corotating shift 1-form
`(h_y(y), h_φ(y))` satisfying the 4D pure-vacuum near-horizon Ricci equations on `(-1, 1)` is
uniquely the extremal Kerr / NHEK horizon geometry:
- `P(y) = 2 * (1 - y ^ 2) / (1 + y ^ 2)`,
- `h_y(y) = -2 * y / (1 + y ^ 2)`,
- `(h_φ(y)) ^ 2 = (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) ^ 2` (specifically `h_φ = 4(1-y²)/(1+y²)²`
  or `h_φ = -4(1-y²)/(1+y²)²`). -/
theorem near_horizon_axisymmetric_vacuum_ode_unique
    {P h_y h_φ : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1))
    (hhy_cont : ContinuousOn h_y (Icc (-1 : ℝ) 1))
    (hP_C3 : ContDiffOn ℝ 3 P (Ioo (-1 : ℝ) 1))
    (hhy_C2 : ContDiffOn ℝ 2 h_y (Ioo (-1 : ℝ) 1))
    (hhφ_C1 : ContDiffOn ℝ 1 h_φ (Ioo (-1 : ℝ) 1))
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hP_neg1 : P (-1) = 0)
    (hP_pos1 : P 1 = 0)
    (hdP_neg1 : HasDerivWithinAt P 2 (Icc (-1 : ℝ) 1) (-1))
    (hdP_pos1 : HasDerivWithinAt P (-2) (Icc (-1 : ℝ) 1) 1)
    (heq_yφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y = 0)
    (heq_yy : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2) * (h_y y) ^ 2 = 0)
    (heq_φφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(1 / 2) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2) * (h_φ y) ^ 2 = 0) :
    (∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, h_φ y = σ * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) := by
  have hP_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ P y := fun y hy =>
    ((hP_C3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffAt
      (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hP_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv P) y := by
    have hc : ContDiffOn ℝ 2 (deriv P) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) P (Ioo (-1 : ℝ) 1) := by exact_mod_cast hP_C3
      exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
    intro y hy
    exact ((hc.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt
      (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hP_d3 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv (deriv P)) y := by
    have hc1 : ContDiffOn ℝ 2 (deriv P) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) P (Ioo (-1 : ℝ) 1) := by exact_mod_cast hP_C3
      exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
    have hc2 : ContDiffOn ℝ 1 (deriv (deriv P)) (Ioo (-1 : ℝ) 1) := by
      have h2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (deriv P) (Ioo (-1 : ℝ) 1) := by exact_mod_cast hc1
      exact h2.deriv_of_isOpen isOpen_Ioo le_rfl
    intro y hy
    exact (hc2.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hhy_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_y y := fun y hy =>
    ((hhy_C2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt
      (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hhy_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv h_y) y := by
    have hc : ContDiffOn ℝ 1 (deriv h_y) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) h_y (Ioo (-1 : ℝ) 1) := by exact_mod_cast hhy_C2
      exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
    intro y hy
    exact (hc.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hhφ_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_φ y := fun y hy =>
    (hhφ_C1.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  rcases near_horizon_integrating_factor_quadratic hhy_cont hP_d1 hhy_d1 hhy_d2 hhφ_d1
      hP_pos heq_yφ heq_yy heq_φφ with ⟨A₁, A₂, k, hk_sq, hΓp_pos, hhy_rel, hΓp_hφ⟩
  -- β(y) := (1 + A₁ y + A₂ y²) * P(y) satisfies Γ_p β'' - Γ_p' β' + Γ_p'' β = 0 and β''' = 0
  let Γ_p : ℝ → ℝ := fun y => 1 + A₁ * y + A₂ * y ^ 2
  have hΓp_d1 : ∀ y : ℝ, HasDerivAt Γ_p (A₁ + 2 * A₂ * y) y :=
    fun y => hasDerivAt_quad 1 A₁ A₂ y
  let β : ℝ → ℝ := fun y => Γ_p y * P y
  have hβ_cont : ContinuousOn β (Icc (-1 : ℝ) 1) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).continuousOn.mul hP_cont
  have hβ_d1_has : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt β ((A₁ + 2 * A₂ * y) * P y + Γ_p y * deriv P y) y :=
    fun y hy => (hΓp_d1 y).mul (hP_d1 y hy).hasDerivAt
  have hβ_d2_has : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv β)
        (2 * A₂ * P y + 2 * (A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y) y := by
    intro y hy
    have hev : deriv β =ᶠ[𝓝 y] fun s => (A₁ + 2 * A₂ * s) * P s + Γ_p s * deriv P s := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact (hβ_d1_has s hs).deriv
    have hlin : HasDerivAt (fun s : ℝ => A₁ + 2 * A₂ * s) (2 * A₂) y :=
      hasDerivAt_lin A₁ (2 * A₂) y
    have hd : HasDerivAt (fun s => (A₁ + 2 * A₂ * s) * P s + Γ_p s * deriv P s)
        ((2 * A₂ * P y + (A₁ + 2 * A₂ * y) * deriv P y) +
          ((A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y)) y :=
      (hlin.mul (hP_d1 y hy).hasDerivAt).add ((hΓp_d1 y).mul (hP_d2 y hy).hasDerivAt)
    have hval : (2 * A₂ * P y + (A₁ + 2 * A₂ * y) * deriv P y) +
        ((A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y) =
        2 * A₂ * P y + 2 * (A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y := by ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  have hβ_ode : ∀ y ∈ Ioo (-1 : ℝ) 1,
      Γ_p y * deriv (deriv β) y - (A₁ + 2 * A₂ * y) * deriv β y + 2 * A₂ * β y = 0 := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have hΓp_ne : Γ_p y ≠ 0 := (hΓp_pos y (Ioo_subset_Icc_self hy)).ne'
    have hy_eq : h_y y = -(A₁ + 2 * A₂ * y) / Γ_p y := by
      rw [eq_div_iff hΓp_ne]
      exact (hhy_rel y hy).symm
    have hhφ_sq : (h_φ y) ^ 2 = k ^ 2 * (P y) ^ 2 / (Γ_p y) ^ 2 := by
      have h1 : Γ_p y * h_φ y = k * P y := hΓp_hφ y hy
      rw [eq_div_iff (pow_ne_zero 2 hΓp_ne)]
      calc (h_φ y) ^ 2 * (Γ_p y) ^ 2 = (Γ_p y * h_φ y) ^ 2 := by ring
        _ = (k * P y) ^ 2 := by rw [h1]
        _ = k ^ 2 * (P y) ^ 2 := by ring
    have hφφ := heq_φφ y hy
    rw [hy_eq, hhφ_sq] at hφφ
    have hP_ode : (Γ_p y) ^ 2 * deriv (deriv P) y +
        Γ_p y * (A₁ + 2 * A₂ * y) * deriv P y + k ^ 2 * P y = 0 := by
      have hm := congr_arg (fun z => -2 * (Γ_p y) ^ 2 / P y * z) hφφ
      field_simp [hPy, hΓp_ne] at hm
      nlinarith [hm, hP_pos y hy]
    rw [(hβ_d2_has y hy).deriv, (hβ_d1_has y hy).deriv]
    calc Γ_p y * (2 * A₂ * P y + 2 * (A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y) -
          (A₁ + 2 * A₂ * y) * ((A₁ + 2 * A₂ * y) * P y + Γ_p y * deriv P y) + 2 * A₂ * β y
        = (Γ_p y) ^ 2 * deriv (deriv P) y +
            Γ_p y * (A₁ + 2 * A₂ * y) * deriv P y + (4 * A₂ - A₁ ^ 2) * P y := by
          dsimp [β, Γ_p]; ring
      _ = (Γ_p y) ^ 2 * deriv (deriv P) y +
            Γ_p y * (A₁ + 2 * A₂ * y) * deriv P y + k ^ 2 * P y := by rw [← hk_sq]
      _ = 0 := hP_ode
  have hβ_d3_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (deriv β)) 0 y := by
    intro y hy
    have hdd_diff : DifferentiableAt ℝ (deriv (deriv β)) y := by
      have hev : deriv (deriv β) =ᶠ[𝓝 y] fun s =>
          2 * A₂ * P s + 2 * (A₁ + 2 * A₂ * s) * deriv P s + Γ_p s * deriv (deriv P) s := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
        exact (hβ_d2_has s hs).deriv
      have hlin_d : DifferentiableAt ℝ (fun s : ℝ => 2 * (A₁ + 2 * A₂ * s)) y :=
        (differentiableAt_const A₁ |>.add (differentiableAt_id.const_mul (2 * A₂))).const_mul 2
      have hd_rhs : DifferentiableAt ℝ
          (fun s => 2 * A₂ * P s + 2 * (A₁ + 2 * A₂ * s) * deriv P s +
            Γ_p s * deriv (deriv P) s) y :=
        (((hP_d1 y hy).const_mul (2 * A₂)).add (hlin_d.mul (hP_d2 y hy))).add
          ((hΓp_d1 y).differentiableAt.mul (hP_d3 y hy))
      exact hd_rhs.congr_of_eventuallyEq hev
    have hev0 : (fun s =>
        Γ_p s * deriv (deriv β) s - (A₁ + 2 * A₂ * s) * deriv β s + 2 * A₂ * β s) =ᶠ[𝓝 y]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hβ_ode s hs
    have hlin : HasDerivAt (fun s : ℝ => A₁ + 2 * A₂ * s) (2 * A₂) y :=
      hasDerivAt_lin A₁ (2 * A₂) y
    have hd1_β : HasDerivAt β (deriv β y) y := (hβ_d1_has y hy).differentiableAt.hasDerivAt
    have hd2_β : HasDerivAt (deriv β) (deriv (deriv β) y) y :=
      (hβ_d2_has y hy).differentiableAt.hasDerivAt
    have hd_lhs : HasDerivAt
        (fun s => Γ_p s * deriv (deriv β) s - (A₁ + 2 * A₂ * s) * deriv β s + 2 * A₂ * β s)
        (Γ_p y * deriv (deriv (deriv β)) y) y := by
      have hp := (((hΓp_d1 y).mul hdd_diff.hasDerivAt).sub (hlin.mul hd2_β)).add
        (hd1_β.const_mul (2 * A₂))
      convert hp using 1; ring
    have heq0 : Γ_p y * deriv (deriv (deriv β)) y = 0 :=
      hd_lhs.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev0)
    have hΓp_ne : Γ_p y ≠ 0 := (hΓp_pos y (Ioo_subset_Icc_self hy)).ne'
    have hd3 : deriv (deriv (deriv β)) y = 0 := (mul_eq_zero.mp heq0).resolve_left hΓp_ne
    rw [← hd3]; exact hdd_diff.hasDerivAt
  let B₀ : ℝ := β 0
  let B₁ : ℝ := deriv β 0
  let B₂ : ℝ := deriv (deriv β) 0 / 2
  have hβ_poly : ∀ y ∈ Icc (-1 : ℝ) 1, β y = B₀ + B₁ * y + B₂ * y ^ 2 :=
    eq_quadratic_on_Icc_of_third_deriv_zero hβ_cont
      (fun y hy => (hβ_d1_has y hy).differentiableAt)
      (fun y hy => (hβ_d2_has y hy).differentiableAt)
      hβ_d3_zero
  -- Pole boundary conditions at y = ±1 uniquely determine A₁ = 0, A₂ = 1, B₀ = 2, B₁ = 0, B₂ = -2
  have hβ_neg1 : β (-1) = 0 := by dsimp [β]; rw [hP_neg1, mul_zero]
  have hβ_pos1 : β 1 = 0 := by dsimp [β]; rw [hP_pos1, mul_zero]
  have hB1 : B₁ = 0 := by
    have hm1 := hβ_poly (-1) ⟨by norm_num, by norm_num⟩
    have hp1 := hβ_poly 1 ⟨by norm_num, by norm_num⟩
    rw [hβ_neg1] at hm1; rw [hβ_pos1] at hp1
    linarith
  have hB2 : B₂ = -B₀ := by
    have hp1 := hβ_poly 1 ⟨by norm_num, by norm_num⟩
    rw [hβ_pos1, hB1] at hp1
    linarith
  have hB0_pos : 0 < B₀ := by
    have h0 : B₀ = Γ_p 0 * P 0 := rfl
    have hΓp0 : Γ_p 0 = 1 := by dsimp [Γ_p]; ring
    rw [h0, hΓp0, one_mul]
    exact hP_pos 0 ⟨by norm_num, by norm_num⟩
  let β_q : ℝ → ℝ := fun y => B₀ * (1 - y ^ 2)
  have hβ_eq_q : EqOn β β_q (Icc (-1 : ℝ) 1) := by
    intro y hy
    rw [hβ_poly y hy, hB1, hB2]; dsimp [β_q]; ring
  have hdβq : ∀ y : ℝ, HasDerivAt β_q (-2 * B₀ * y) y := by
    intro y
    have h := hasDerivAt_quad B₀ 0 (-B₀) y
    have hfun : (fun s : ℝ => B₀ + 0 * s + -B₀ * s ^ 2) = β_q := by ext s; dsimp [β_q]; ring
    have hval : 0 + 2 * (-B₀) * y = -2 * B₀ * y := by ring
    rwa [hfun, hval] at h
  have hud_neg1 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) (-1) :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) (-1) ⟨le_rfl, by norm_num⟩
  have hud_pos1 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
  have hbc_neg1 : 2 * B₀ = 2 * (1 - A₁ + A₂) := by
    have hd_prod : HasDerivWithinAt β
        ((A₁ + 2 * A₂ * (-1)) * P (-1) + Γ_p (-1) * 2) (Icc (-1 : ℝ) 1) (-1) :=
      (hΓp_d1 (-1)).hasDerivWithinAt.mul hdP_neg1
    rw [hP_neg1, mul_zero, zero_add] at hd_prod
    have hd_poly : HasDerivWithinAt β (-2 * B₀ * (-1)) (Icc (-1 : ℝ) 1) (-1) :=
      ((hdβq (-1)).hasDerivWithinAt).congr hβ_eq_q (hβ_eq_q ⟨le_rfl, by norm_num⟩)
    have heq : -2 * B₀ * (-1) = Γ_p (-1) * 2 :=
      (hd_poly.derivWithin hud_neg1).symm.trans (hd_prod.derivWithin hud_neg1)
    dsimp [Γ_p] at heq
    linarith
  have hbc_pos1 : -2 * B₀ = -2 * (1 + A₁ + A₂) := by
    have hd_prod : HasDerivWithinAt β
        ((A₁ + 2 * A₂ * 1) * P 1 + Γ_p 1 * (-2)) (Icc (-1 : ℝ) 1) 1 :=
      (hΓp_d1 1).hasDerivWithinAt.mul hdP_pos1
    rw [hP_pos1, mul_zero, zero_add] at hd_prod
    have hd_poly : HasDerivWithinAt β (-2 * B₀ * 1) (Icc (-1 : ℝ) 1) 1 :=
      ((hdβq 1).hasDerivWithinAt).congr hβ_eq_q (hβ_eq_q ⟨by norm_num, le_rfl⟩)
    have heq : -2 * B₀ * 1 = Γ_p 1 * (-2) :=
      (hd_poly.derivWithin hud_pos1).symm.trans (hd_prod.derivWithin hud_pos1)
    dsimp [Γ_p] at heq
    linarith
  have hA1 : A₁ = 0 := by linarith [hbc_neg1, hbc_pos1]
  have hB0_eq : B₀ = 1 + A₂ := by linarith [hbc_pos1, hA1]
  have hA2 : A₂ = 1 := by
    have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hode0 := hβ_ode 0 h0_in
    have hΓp0 : Γ_p 0 = 1 := by dsimp [Γ_p]; ring
    have hddβ0 : deriv (deriv β) 0 = -2 * B₀ := by
      have h1 : B₂ = deriv (deriv β) 0 / 2 := rfl
      linarith [hB2, h1]
    have hβ0 : β 0 = B₀ := rfl
    rw [hΓp0, hA1, hddβ0, hβ0] at hode0
    nlinarith [hB0_pos, hode0]
  have hB0_val : B₀ = 2 := by linarith [hB0_eq, hA2]
  have hP_final : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    intro y hy
    have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
    have hβ_y : (1 + y ^ 2) * P y = 2 * (1 - y ^ 2) := by
      have h1 := hβ_eq_q hy
      dsimp [β, Γ_p, β_q] at h1
      rw [hA1, hA2, hB0_val] at h1
      linarith
    rw [eq_div_iff h1y2, mul_comm]
    exact hβ_y
  have hhy_final : ∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2) := by
    have hhy_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2) := by
      intro y hy
      have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
      have h1 := hhy_rel y hy
      rw [hA1, hA2] at h1
      rw [eq_div_iff h1y2]
      linarith
    let h_target : ℝ → ℝ := fun y => -2 * y / (1 + y ^ 2)
    have ht_cont : ContinuousOn h_target (Icc (-1 : ℝ) 1) := by
      refine ContinuousOn.div ((continuous_const.mul continuous_id).continuousOn)
        ((continuous_const.add (continuous_pow 2)).continuousOn) ?_
      intro y _; nlinarith
    exact eqOn_Icc_of_eqOn_Ioo hhy_cont ht_cont (fun y hy => hhy_Ioo y hy)
  have hk_four : k ^ 2 = 4 := by
    rw [hk_sq, hA1, hA2]; ring
  have hk_cases : k = 2 ∨ k = -2 := by
    have hsq : (k - 2) * (k + 2) = 0 := by nlinarith [hk_four]
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨hP_final, hhy_final, ?_⟩
  rcases hk_cases with hk2 | hkm2
  · refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
    have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
    have h1 := hΓp_hφ y hy
    rw [hA1, hA2, hP_final y (Ioo_subset_Icc_self hy), hk2] at h1
    have h1' : (1 + y ^ 2) * h_φ y = 2 * (2 * (1 - y ^ 2) / (1 + y ^ 2)) := by linarith
    have hφ_eq : h_φ y = (2 * (2 * (1 - y ^ 2) / (1 + y ^ 2))) / (1 + y ^ 2) := by
      rw [eq_div_iff h1y2, mul_comm]; exact h1'
    rw [hφ_eq, mul_div_assoc, div_div, ← sq]
    ring
  · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
    have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
    have h1 := hΓp_hφ y hy
    rw [hA1, hA2, hP_final y (Ioo_subset_Icc_self hy), hkm2] at h1
    have h1' : (1 + y ^ 2) * h_φ y = -2 * (2 * (1 - y ^ 2) / (1 + y ^ 2)) := by linarith
    have hφ_eq : h_φ y = (-2 * (2 * (1 - y ^ 2) / (1 + y ^ 2))) / (1 + y ^ 2) := by
      rw [eq_div_iff h1y2, mul_comm]; exact h1'
    rw [hφ_eq, mul_div_assoc, div_div, ← sq]
    ring

/-- Exact algebraic radial calibration identity for the extremal Kerr / NHEK horizon profiles:
with `P(y) = 2(1 - y²)/(1 + y²)`, `h_y(y) = -2y/(1 + y²)`, `h_φ(y) = ±4(1 - y²)/(1 + y²)²`,
`R_0² = 2 a₀²`, `Γ_DL(y) = a₀²(1 + y²)`, and
`F_aff(y) = (1/2) |h|_{γ_0}² - (1/2) ∂_y ((P / (2 a₀²)) h_y)`, the boosted radial invariant
`|h_boost|_{γ_0}² - Γ_DL(y)² * F_aff(y)` equals `+Γ_DL(y) = a₀²(1 + y²)` identically (`0 sorry`). -/
lemma near_horizon_extremal_kerr_radial_calibration {a₀ σ y : ℝ}
    (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    let P := 2 * (1 - y ^ 2) / (1 + y ^ 2)
    let h_y := -2 * y / (1 + y ^ 2)
    let h_φ := σ * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)
    let Γ_DL := a₀ ^ 2 * (1 + y ^ 2)
    let norm_h_sq :=
      (P / (2 * a₀ ^ 2)) * h_y ^ 2 + 4 * (1 - y ^ 2) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3)
    let div_h := -2 * (1 - 6 * y ^ 2 + y ^ 4) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3)
    let F_aff := (1 / 2) * norm_h_sq - (1 / 2) * div_h
    let norm_hboost_sq := 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)
    h_φ ^ 2 = 16 * (1 - y ^ 2) ^ 2 / (1 + y ^ 2) ^ 4 ∧
    norm_hboost_sq - Γ_DL ^ 2 * F_aff = Γ_DL := by
  have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · field_simp [h1y2]
    rw [hσ2]
    ring
  · field_simp [ha₀, h1y2]
    ring

end TruthMines.RotatingDegenerateHawkingRigidity
