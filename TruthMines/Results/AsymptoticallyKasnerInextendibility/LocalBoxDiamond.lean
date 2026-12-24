module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart
public import TruthMines.Core.Geometry.Lorentzian.CausalCone
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Sub-Ballistic Collar Boxes, Box-Confined Causal Diamonds, and `(7 / 4)`-Lipschitz First-Exit Boundary Graphs

This module localizes Sbierski's boundary-graph construction to a single sub-ballistic collar box
`B : LocalCollarBox4 C x_star` around `(0, x_star)` in an inhomogeneous
`C : AsymptoticallyKasnerCollar4 g T` **without** assuming global hyperbolicity, compact global
causal diamonds, or future one-connectedness of `(M, g)`:

1. Collar coordinate quadratic form and exact equivalence between `g`-future-timelike tangent
   vectors and `w 0 < 0` with sub-lapse spatial metric norm (`collar_futureTimelike_iff4`).
2. Construction of a small collar box `(0, T₁] × closedBall x_star R_star` (`exists_localCollarBox4`)
   on which `N_lapse` and `A_sp` satisfy uniform two-sided positive-definite bounds, sub-ballistic
   exponent gap `α_i(x) - q(x) ≤ 1 - δ₀ < 1`, total causal drift `≤ R_star / 16`, and multiplicative
   log-Lipschitz spatial quadratic perturbation control.
3. Box confinement and local causal diamond compactness (`collarBox_future_curve_confined`,
   `homotopy_stays_in_openBox4`): every smooth `g`-future-directed timelike curve starting in
   `B.innerBox` stays inside `(0, T₁) × closedBall x_star (9 R_star / 16)` (`C.hboundary_collar`
   forbids `τ → 0` inside `M`), trapping fixed-endpoint timelike homotopies in compact collar boxes.
4. First-exit `(7 / 4)`-Lipschitz boundary graph (`FirstExitBoxGraph4`, `exists_firstExitBoxGraph4`)
   around `p_ext = γ 1` avoiding the compact top face `{T₁} × closedBall x_star R_star`, with
   `lim_{y₀ ↑ f(z)} τ(y₀, z) = 0` along every vertical ray in the boundary chart.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle
open scoped Manifold ContDiff Matrix BigOperators Classical RealInnerProductSpace

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Chart Fields, Continuous Cone Transitivity, and Collar Metric Characterization -/

lemma norm_joinTimeSpatial4_le (y₀ : ℝ) (y' : Vec3) :
    ‖joinTimeSpatial4 y₀ y'‖ ≤ |y₀| + ‖y'‖ := by
  have hnn : 0 ≤ |y₀| + ‖y'‖ := add_nonneg (abs_nonneg y₀) (norm_nonneg y')
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (joinTimeSpatial4 y₀ y'))]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_vec4_split, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]
  have hprod : 0 ≤ |y₀| * ‖y'‖ := mul_nonneg (abs_nonneg y₀) (norm_nonneg y')
  nlinarith [sq_abs y₀]

lemma abs_apply_le_norm4 (y : Vec4) (a : Fin 4) : |y a| ≤ ‖y‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg y)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ‖y a‖ ^ 2 ≤ ∑ i : Fin 4, ‖y i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖y i‖) (Finset.mem_univ a)
  simpa [Real.norm_eq_abs, sq_abs] using h1

lemma abs_apply_le_norm3 (x : Vec3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ‖x i‖ ^ 2 ≤ ∑ j : Fin 3, ‖x j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using h1

lemma spatialProj4_linear (a b : ℝ) (u v : Vec4) :
    spatialProj4 (a • u + b • v) = a • spatialProj4 u + b • spatialProj4 v := by
  ext i; simp [spatialProj4]

/-- Continuous linear equivalence `(ℝ × Vec3) ≃L[ℝ] Vec4` given by `joinTimeSpatial4`. -/
def joinTimeSpatialCLE4 : (ℝ × Vec3) ≃L[ℝ] Vec4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => joinTimeSpatial4 p.1 p.2
      invFun := fun y => (y 0, spatialProj4 y)
      map_add' := fun _ _ => by ext a; fin_cases a <;> rfl
      map_smul' := fun _ _ => by ext a; fin_cases a <;> rfl
      left_inv := fun ⟨t, x⟩ => by simp
      right_inv := fun y => joinTimeSpatial4_spatialProj4 y }

lemma atlasChart_field_eq_sum4
    {X : Type*} [TopologicalSpace X] [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (c : OpenPartialHomeomorph X Vec4) (q : X) (v : Vec4) :
    AtlasChart.field c v q = ∑ i : Fin 4, v i • AtlasChart.field c (basisVec4 i) q := by
  have hv : v = ∑ i : Fin 4, v i • basisVec4 i := by
    ext j; rw [Fin.sum_univ_four]; fin_cases j <;> simp [basisVec4_apply]
  conv_lhs => rw [hv]
  change (mfderiv I₄ I₄ c q).inverse (∑ i : Fin 4, v i • basisVec4 i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; rfl

lemma cMetricInChart4_form_field4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) {y : Vec4} (_hy : y ∈ c.target) (u v : Vec4) :
    g_ext.form (c.symm y) (AtlasChart.field c u (c.symm y)) (AtlasChart.field c v (c.symm y)) =
      ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext c y a b * u a * v b := by
  rw [atlasChart_field_eq_sum4 c (c.symm y) u, atlasChart_field_eq_sum4 c (c.symm y) v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp [cMetricInChart4]
  ring

lemma contMDiff_and_velocity_of_chartCurve4
    {X : Type*} [TopologicalSpace X] [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (c : OpenPartialHomeomorph X Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ X)
    {α : ℝ → Vec4} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hα_mem : ∀ τ : ℝ, α τ ∈ c.target) :
    ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ (fun τ => c.symm (α τ)) ∧
      ∀ t : ℝ, curveVelocity (I := I₄) (fun τ => c.symm (α τ)) t =
        AtlasChart.field c (deriv α t) (c.symm (α t)) := by
  let γ : ℝ → X := fun τ => c.symm (α τ)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ := fun τ =>
    (contMDiffAt_symm_of_mem_maximalAtlas hc (hα_mem τ)).comp τ hα.contMDiff.contMDiffAt
  refine ⟨hγ, fun t => ?_⟩
  have hγt_src : γ t ∈ c.source := c.map_target (hα_mem t)
  obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hγt_src
  apply Jc.injective
  change Jc.toContinuousLinearMap (curveVelocity (I := I₄) γ t) =
    Jc.toContinuousLinearMap (AtlasChart.field c (deriv α t) (γ t))
  rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
  rw [AtlasChart.push_field c hc (deriv α t) hγt_src]
  have hc_md : MDifferentiableAt I₄ I₄ c (γ t) :=
    (contMDiffAt_of_mem_maximalAtlas hc hγt_src).mdifferentiableAt (by simp)
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ t := hγ.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t hc_md hγ_md
  have h_eq : c ∘ γ = α := funext fun u => c.right_inv (hα_mem u)
  have h1 : mfderiv I₄ I₄ c (γ t) (curveVelocity (I := I₄) γ t) =
      mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ γ) t (1 : ℝ) := by
    dsimp [curveVelocity]
    rw [hcomp]
    rfl
  rw [h1, h_eq, mfderiv_eq_fderiv]
  exact (hα.differentiable (by simp) t).hasFDerivAt.hasDerivAt.deriv.symm

lemma real_rpow_eq_pow (a b : ℝ) : Real.rpow a b = a ^ b := rfl

lemma collar_hmetric_at_source4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) {p : M} (hp : p ∈ C.chart.source) :
    let y := C.chart p
    let τ := y 0
    let x := spatialProj4 y
    let e := fun μ : Fin 4 => AtlasChart.field C.chart (basisVec4 μ) p
    g.form p (e 0) (e 0) = -(Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) ∧
    (∀ i : Fin 3, g.form p (e 0) (e i.succ) = 0) ∧
    (∀ i j : Fin 3, g.form p (e i.succ) (e j.succ) =
      Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j) ∧
    g.form p (T.field p) (-(e 0)) < 0 := by
  dsimp only
  set y : Vec4 := C.chart p with hy_def
  have hy : y ∈ C.chart.target := hy_def ▸ C.chart.map_source hp
  have hp_eq : C.chart.symm y = p := hy_def ▸ C.chart.left_inv hp
  clear_value y
  clear hy_def hp
  subst hp_eq
  obtain ⟨h00, h0i, hij⟩ := C.hmetric y hy
  exact ⟨h00, h0i, hij, C.htime_orient y hy⟩

/-- Collar coordinate expression for `g.form p v v` and `g.form p (-∂_τ) v`. -/
lemma collar_metric_quad_and_pair4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) {p : M} (hp : p ∈ C.chart.source)
    (v : TangentSpace I₄ p) :
    let y := C.chart p
    let τ := y 0
    let x := spatialProj4 y
    let w : Vec4 := mvfderiv I₄ C.chart p v
    g.form p v v =
      -(Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) * (w 0) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * w i.succ * w j.succ ∧
    g.form p (-AtlasChart.field C.chart (basisVec4 0) p) v =
      (Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) * w 0 := by
  intro y τ x w
  obtain ⟨h00', h0i', hij', _⟩ := collar_hmetric_at_source4 C hp
  let e := fun μ : Fin 4 => AtlasChart.field C.chart (basisVec4 μ) p
  change g.form p (e 0) (e 0) = -(Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) at h00'
  change ∀ i : Fin 3, g.form p (e 0) (e i.succ) = 0 at h0i'
  change ∀ i j : Fin 3, g.form p (e i.succ) (e j.succ) =
    Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j at hij'
  have horth_i0 : ∀ i : Fin 3, g.form p (e i.succ) (e 0) = 0 := fun i => by
    rw [g.symmetric]; exact h0i' i
  have hv_frame : v = ∑ μ : Fin 4, w μ • e μ := by
    have hf := (AtlasConnection.frame_velocity C.chart C.chart_mem p hp v).symm
    change v = AtlasChart.field C.chart w p at hf
    rw [hf, atlasChart_field_eq_sum4 C.chart p w]
  rw [hv_frame]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  constructor
  · rw [Fin.sum_univ_four]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, h3,
      h00', h0i', horth_i0, hij', Fin.sum_univ_three]
    ring
  · rw [Fin.sum_univ_four]
    change g.form p (-(e 0)) (w 0 • e 0 + w 1 • e 1 + w 2 • e 2 + w 3 • e 3) = _
    simp only [map_neg, map_add, map_smul, neg_apply, smul_eq_mul,
      h1, h2, h3, h00', h0i']
    ring

/-- Exact collar characterization of `g`-future-directed timelike vectors: `v` is `g`-timelike and
`T`-future-directed (`g(T, v) < 0`) iff `w 0 < 0` and the spatial metric norm is strictly below the
lapse square. -/
lemma collar_futureTimelike_iff4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) {p : M} (hp : p ∈ C.chart.source)
    (v : TangentSpace I₄ p) :
    let y := C.chart p
    let τ := y 0
    let x := spatialProj4 y
    let w : Vec4 := mvfderiv I₄ C.chart p v
    (g.form p v v < 0 ∧ g.form p (T.field p) v < 0) ↔
      (w 0 < 0 ∧
        ∑ i : Fin 3, ∑ j : Fin 3,
          Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * w i.succ * w j.succ <
            (Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) * (w 0) ^ 2) := by
  intro y τ x w
  have hy : y ∈ C.chart.target := C.chart.map_source hp
  have hy_mem : τ ∈ Set.Ioo 0 C.T₀ ∧ x ∈ C.U_sp := by
    have ht := C.htarget; rw [ht] at hy; exact hy
  obtain ⟨h00', _, _, hT_ne0'⟩ := collar_hmetric_at_source4 C hp
  obtain ⟨hq_eq, hp_pair⟩ := collar_metric_quad_and_pair4 C hp v
  have hN_pos : 0 < C.N_lapse τ x := C.hN_pos τ hy_mem.1 x hy_mem.2
  have hlap_pos : 0 < Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hy_mem.1.1 _) (sq_pos_of_pos hN_pos)
  let ne0 := -AtlasChart.field C.chart (basisVec4 0) p
  have hne0_time : g.form p ne0 ne0 < 0 := by
    dsimp [ne0]; simp only [map_neg, neg_apply, neg_neg]
    change g.form p (AtlasChart.field C.chart (basisVec4 0) p)
      (AtlasChart.field C.chart (basisVec4 0) p) =
      -(Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) at h00'
    linarith [h00', hlap_pos]
  have hT_ne0 : g.form p (T.field p) ne0 < 0 := hT_ne0'
  constructor
  · rintro ⟨hv_time, hv_fut⟩
    have hv_nz : v ≠ 0 := fun hz => by simp [hz] at hv_time
    have hpair_neg : g.form p ne0 v < 0 :=
      g.pair_neg_of_future (T.timelike p) hne0_time hT_ne0 ⟨hv_time.le, hv_fut.le⟩ hv_nz
    change g.form p ne0 v = (Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) * w 0 at hp_pair
    rw [hp_pair] at hpair_neg
    have hw0 : w 0 < 0 := neg_pos.mp (by nlinarith [hpair_neg, hlap_pos])
    exact ⟨hw0, by linarith [hv_time, hq_eq]⟩
  · rintro ⟨hw0, hsp_lt⟩
    have hv_time : g.form p v v < 0 := by linarith [hq_eq, hsp_lt]
    have hv_nz : v ≠ 0 := fun hz => by simp [hz] at hv_time
    change g.form p ne0 v = (Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) * w 0 at hp_pair
    have hpair_neg : g.form p ne0 v < 0 := by
      rw [hp_pair]; exact mul_neg_of_pos_of_neg hlap_pos hw0
    have hne0_T : g.form p ne0 (T.field p) < 0 := by rw [g.symmetric]; exact hT_ne0
    have hv_fut : g.form p (T.field p) v < 0 :=
      g.pair_neg_of_future hne0_time (T.timelike p) hne0_T ⟨hv_time.le, hpair_neg.le⟩ hv_nz
    exact ⟨hv_time, hv_fut⟩

/-! ### 2. Elementary Exponential/Logarithmic Bounds and `LocalCollarBox4` -/

lemma abs_exp_sub_one_le_two_abs {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.exp s - 1| ≤ 2 * |s| := by
  have hs_bounds := abs_le.mp hs
  have h_lo : -2 * |s| ≤ Real.exp s - 1 := by
    have h1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
    have h2 : -|s| ≤ s := neg_abs_le s
    have h3 : 0 ≤ |s| := abs_nonneg s
    linarith
  have h_hi : Real.exp s - 1 ≤ 2 * |s| := by
    have h1 : -s + 1 ≤ Real.exp (-s) := Real.add_one_le_exp (-s)
    have hpos : 0 < 1 - s := by linarith [hs_bounds.2]
    have hprod : 1 ≤ (1 - s) * (1 + 2 * |s|) := by
      have h_ge : s ≤ |s| := le_abs_self s
      have h_nn : 0 ≤ |s| := abs_nonneg s
      nlinarith [hs_bounds.1, hs_bounds.2]
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    have hinv : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : (1 - s) * Real.exp s ≤ 1 := by nlinarith [h1, hexp_pos, hinv]
    nlinarith [hprod, h2, hpos, hexp_pos]
  rw [abs_le]
  exact ⟨by linarith, h_hi⟩

lemma log_rpow_small_bound {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1) :
    (1 + |Real.log τ|) * Real.rpow τ δ₀ ≤ (1 + 2 / δ₀) * Real.rpow τ (δ₀ / 2) := by
  simp only [real_rpow_eq_pow]
  have hlog_nonpos : Real.log τ ≤ 0 := Real.log_nonpos hτ_pos.le hτ_le1
  have habs_log : |Real.log τ| = -Real.log τ := abs_of_nonpos hlog_nonpos
  let L : ℝ := -Real.log τ
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  have hexp_ineq : (δ₀ / 2) * L + 1 ≤ Real.exp ((δ₀ / 2) * L) :=
    Real.add_one_le_exp ((δ₀ / 2) * L)
  have hexp_eq : Real.exp ((δ₀ / 2) * L) = τ ^ (-(δ₀ / 2)) := by
    rw [Real.rpow_def_of_pos hτ_pos]
    dsimp [L]; ring_nf
  have hrpow_prod : τ ^ (-(δ₀ / 2)) * τ ^ (δ₀ / 2) = 1 := by
    rw [← Real.rpow_add hτ_pos, neg_add_cancel, Real.rpow_zero]
  have hr_pos : 0 < τ ^ (δ₀ / 2) := Real.rpow_pos_of_pos hτ_pos _
  have hL_rpow : L * τ ^ (δ₀ / 2) ≤ 2 / δ₀ := by
    have hmul : ((δ₀ / 2) * L + 1) * τ ^ (δ₀ / 2) ≤ 1 := by
      calc ((δ₀ / 2) * L + 1) * τ ^ (δ₀ / 2)
          ≤ Real.exp ((δ₀ / 2) * L) * τ ^ (δ₀ / 2) :=
            mul_le_mul_of_nonneg_right hexp_ineq hr_pos.le
        _ = 1 := by rw [hexp_eq, hrpow_prod]
    have h1 : (δ₀ / 2) * (L * τ ^ (δ₀ / 2)) ≤ 1 := by nlinarith [hmul, hr_pos]
    rw [le_div_iff₀ hδ₀]
    linarith
  have hr_le1 : τ ^ (δ₀ / 2) ≤ 1 :=
    Real.rpow_le_one hτ_pos.le hτ_le1 (by positivity)
  have hr_split : τ ^ δ₀ = τ ^ (δ₀ / 2) * τ ^ (δ₀ / 2) := by
    rw [← Real.rpow_add hτ_pos]; ring_nf
  rw [habs_log, hr_split]
  change (1 + L) * (τ ^ (δ₀ / 2) * τ ^ (δ₀ / 2)) ≤ _
  have hsum : (1 + L) * τ ^ (δ₀ / 2) ≤ 1 + 2 / δ₀ := by linarith [hr_le1, hL_rpow]
  calc (1 + L) * (τ ^ (δ₀ / 2) * τ ^ (δ₀ / 2))
      = ((1 + L) * τ ^ (δ₀ / 2)) * τ ^ (δ₀ / 2) := by ring
    _ ≤ (1 + 2 / δ₀) * τ ^ (δ₀ / 2) :=
        mul_le_mul_of_nonneg_right hsum hr_pos.le

lemma sum_abs_vec3_sq_le (u : Vec3) :
    (∑ i : Fin 3, |u i|) ^ 2 ≤ 3 * ‖u‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_three, hnorm]
  have h0 : |u 0| ^ 2 = (u 0) ^ 2 := sq_abs (u 0)
  have h1 : |u 1| ^ 2 = (u 1) ^ 2 := sq_abs (u 1)
  have h2 : |u 2| ^ 2 = (u 2) ^ 2 := sq_abs (u 2)
  nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|), sq_nonneg (|u 1| - |u 2|)]

lemma matrix3_bilinear_bound (M : Matrix (Fin 3) (Fin 3) ℝ) {B_M : ℝ} (hB_nn : 0 ≤ B_M)
    (hM : ∀ i j : Fin 3, |M i j| ≤ B_M) (a b : Vec3) :
    |∑ i : Fin 3, ∑ j : Fin 3, M i j * a i * b j| ≤ 3 * B_M * ‖a‖ * ‖b‖ := by
  have hsum_a : ∑ i : Fin 3, |a i| ≤ √3 * ‖a‖ := by
    have h1 : (∑ i : Fin 3, |a i|) ^ 2 ≤ (√3 * ‖a‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact sum_abs_vec3_sq_le a
    have hnn1 : 0 ≤ ∑ i : Fin 3, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hnn2 : 0 ≤ √3 * ‖a‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [h1, hnn1, hnn2]
  have hsum_b : ∑ j : Fin 3, |b j| ≤ √3 * ‖b‖ := by
    have h1 : (∑ j : Fin 3, |b j|) ^ 2 ≤ (√3 * ‖b‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact sum_abs_vec3_sq_le b
    have hnn1 : 0 ≤ ∑ j : Fin 3, |b j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hnn2 : 0 ≤ √3 * ‖b‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [h1, hnn1, hnn2]
  calc |∑ i : Fin 3, ∑ j : Fin 3, M i j * a i * b j|
      ≤ ∑ i : Fin 3, |∑ j : Fin 3, M i j * a i * b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M i j * a i * b j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, B_M * (|a i| * |b j|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = B_M * ((∑ i : Fin 3, |a i|) * (∑ j : Fin 3, |b j|)) := by
        simp only [Fin.sum_univ_three]; ring
    _ ≤ B_M * ((√3 * ‖a‖) * (√3 * ‖b‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hB_nn
        exact mul_le_mul hsum_a hsum_b (Finset.sum_nonneg fun j _ => abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = 3 * B_M * ‖a‖ * ‖b‖ := by
        have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
        calc B_M * ((√3 * ‖a‖) * (√3 * ‖b‖)) = B_M * (√3 * √3) * ‖a‖ * ‖b‖ := by ring
          _ = 3 * B_M * ‖a‖ * ‖b‖ := by rw [h3]; ring

/-- Normalized spatial-to-lapse quadratic ratio `Q(τ, x; ξ)` in collar coordinates. -/
def collarNormQuad
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) (τ : ℝ) (x : Vec3) (ξ : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3,
    Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * ξ i * ξ j) /
  (Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2)

/-- Local sub-ballistic collar box around `(0, x_star)` with uniform metric, speed, and
multiplicative spatial perturbation bounds. -/
structure LocalCollarBox4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) (x_star : Vec3) where
  T₁ : ℝ
  R_star : ℝ
  δ₀ : ℝ
  α_neg_max : ℝ
  N_min : ℝ
  N_max : ℝ
  lam_min : ℝ
  lam_max : ℝ
  L_exp : ℝ
  L_coeff : ℝ
  C_speed : ℝ
  C_M : ℝ
  ρ_max : ℝ
  hT₁_pos : 0 < T₁
  hT₁_lt : T₁ < C.T₀
  hT₁_le_quarter : T₁ ≤ 1 / 4
  hR_pos : 0 < R_star
  hball_U : Metric.closedBall x_star R_star ⊆ C.U_sp
  hδ₀_pos : 0 < δ₀
  hδ₀_lt1 : δ₀ < 1
  hα_neg : α_neg_max < 0
  hN_min_pos : 0 < N_min
  hlam_min_pos : 0 < lam_min
  hL_exp_pos : 0 < L_exp
  hC_speed_def : C_speed = N_max / √lam_min
  hC_M_pos : 0 < C_M
  hρ_max_pos : 0 < ρ_max
  hN_bounds : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star,
    N_min ≤ C.N_lapse τ x ∧ C.N_lapse τ x ≤ N_max
  hA_bounds : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star, ∀ ξ : Vec3,
    lam_min * ‖ξ‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j ∧
    ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j ≤ lam_max * ‖ξ‖ ^ 2
  hα0_bound : ∀ x ∈ Metric.closedBall x_star R_star, C.α_exp 0 x ≤ α_neg_max
  hgap_bound : ∀ x ∈ Metric.closedBall x_star R_star, ∀ i : Fin 3,
    C.α_exp i x - C.q_exp x ≤ 1 - δ₀
  hexp_lip : ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
    |C.q_exp x - C.q_exp y| ≤ L_exp * ‖x - y‖ ∧
    ∀ i : Fin 3, |C.α_exp i x - C.α_exp i y| ≤ L_exp * ‖x - y‖
  hcoeff_lip : ∀ τ ∈ Set.Ioc 0 T₁,
    ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
      |C.N_lapse τ x - C.N_lapse τ y| ≤ L_coeff * (1 + |Real.log τ|) * ‖x - y‖ ∧
      ∀ i j : Fin 3, |C.A_sp τ x i j - C.A_sp τ y i j| ≤ L_coeff * (1 + |Real.log τ|) * ‖x - y‖
  hdrift_small : (C_speed / δ₀) * Real.rpow T₁ δ₀ ≤ R_star / 16
  hquad_pert : ∀ τ ∈ Set.Ioc 0 T₁,
    ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
      (1 + |Real.log τ|) * ‖y - x‖ ≤ ρ_max →
      ∀ ξ : Vec3,
        collarNormQuad C τ y ξ ≤
          (1 + C_M * (1 + |Real.log τ|) * ‖y - x‖) * collarNormQuad C τ x ξ
  hlog_rpow_small : ∀ τ ∈ Set.Ioc 0 T₁,
    (1 + |Real.log τ|) * (4 * (C_speed / δ₀) * Real.rpow τ δ₀) ≤
      min ρ_max (min (1 / (4 * C_M)) (Real.log 2 / (2 * L_exp)))

lemma LocalCollarBox4.mem_target
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {τ : ℝ} {x : Vec3}
    (hτ : τ ∈ Set.Ioc 0 B.T₁) (hx : x ∈ Metric.closedBall x_star B.R_star) :
    joinTimeSpatial4 τ x ∈ C.chart.target := by
  rw [C.htarget]
  exact ⟨⟨hτ.1, lt_of_le_of_lt hτ.2 B.hT₁_lt⟩, B.hball_U hx⟩

/-- Open `3 / 4`-radius collar sub-box `(0, T₁) × ball x_star (3 R_star / 4)` in `M`. -/
def LocalCollarBox4.openBox
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : Set M :=
  {p ∈ C.chart.source |
    (C.chart p) 0 ∈ Set.Ioo 0 B.T₁ ∧
    spatialProj4 (C.chart p) ∈ Metric.ball x_star (3 * B.R_star / 4)}

/-- Open `1 / 2`-radius inner collar sub-box `(0, T₁) × ball x_star (R_star / 2)` in `M`. -/
def LocalCollarBox4.innerBox
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : Set M :=
  {p ∈ C.chart.source |
    (C.chart p) 0 ∈ Set.Ioo 0 B.T₁ ∧
    spatialProj4 (C.chart p) ∈ Metric.ball x_star (B.R_star / 2)}

lemma LocalCollarBox4.isOpen_openBox
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : IsOpen B.openBox := by
  let U_y : Set Vec4 :=
    {y : Vec4 | y 0 ∈ Set.Ioo 0 B.T₁ ∧ spatialProj4 y ∈ Metric.ball x_star (3 * B.R_star / 4)}
  have hUy_open : IsOpen U_y :=
    (isOpen_Ioo.preimage contDiff_coord0_vec4.continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialProj4)
  have heq : B.openBox = C.chart.source ∩ C.chart ⁻¹' U_y := rfl
  rw [heq]
  exact C.chart.continuousOn.isOpen_inter_preimage C.chart.open_source hUy_open

lemma LocalCollarBox4.isOpen_innerBox
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : IsOpen B.innerBox := by
  let U_y : Set Vec4 :=
    {y : Vec4 | y 0 ∈ Set.Ioo 0 B.T₁ ∧ spatialProj4 y ∈ Metric.ball x_star (B.R_star / 2)}
  have hUy_open : IsOpen U_y :=
    (isOpen_Ioo.preimage contDiff_coord0_vec4.continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialProj4)
  have heq : B.innerBox = C.chart.source ∩ C.chart ⁻¹' U_y := rfl
  rw [heq]
  exact C.chart.continuousOn.isOpen_inter_preimage C.chart.open_source hUy_open

lemma LocalCollarBox4.innerBox_subset_openBox
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : B.innerBox ⊆ B.openBox := by
  intro p ⟨hp, hτ, hx⟩
  exact ⟨hp, hτ, Metric.ball_subset_ball (by linarith [B.hR_pos]) hx⟩

set_option maxHeartbeats 400000 in
lemma collarNormQuad_spatial_pert4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {x_star : Vec3} {T₁ R_star N_min N_max lam_min B_A L_exp L_coeff ρ_max C_A_pert C_N_pert C_M : ℝ}
    (hN_min_pos : 0 < N_min) (hN_max_pos : 0 < N_max) (hlam_min_pos : 0 < lam_min) (hB_A_pos : 0 < B_A)
    (hL_exp_pos : 0 < L_exp) (hL_coeff_pos : 0 < L_coeff)
    (hρ_le_exp : ρ_max ≤ 1 / (8 * L_exp))
    (hCA_def : C_A_pert = (3 * B_A * (12 * L_exp) + 3 * L_coeff) / lam_min)
    (hCN_def : C_N_pert = 4 * N_max * L_coeff / (N_min ^ 2))
    (hCM_def : C_M = C_A_pert + C_N_pert + C_A_pert * C_N_pert * ρ_max + 1)
    (hexp_lip : ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
      |C.q_exp x - C.q_exp y| ≤ L_exp * ‖x - y‖ ∧
      ∀ i : Fin 3, |C.α_exp i x - C.α_exp i y| ≤ L_exp * ‖x - y‖)
    (hN_bounds : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star,
      N_min ≤ C.N_lapse τ x ∧ C.N_lapse τ x ≤ N_max)
    (hA_entry_bd : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star,
      ∀ i j : Fin 3, |C.A_sp τ x i j| ≤ B_A)
    (hA_lo : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star, ∀ ξ : Vec3,
      lam_min * ‖ξ‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j)
    (hcoeff_lip : ∀ τ ∈ Set.Ioc 0 T₁,
      ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
        |C.N_lapse τ x - C.N_lapse τ y| ≤ L_coeff * (1 + |Real.log τ|) * ‖x - y‖ ∧
        ∀ i j : Fin 3, |C.A_sp τ x i j - C.A_sp τ y i j| ≤ L_coeff * (1 + |Real.log τ|) * ‖x - y‖) :
    ∀ τ ∈ Set.Ioc 0 T₁,
      ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
        (1 + |Real.log τ|) * ‖y - x‖ ≤ ρ_max →
        ∀ ξ : Vec3,
          collarNormQuad C τ y ξ ≤
            (1 + C_M * (1 + |Real.log τ|) * ‖y - x‖) * collarNormQuad C τ x ξ := by
  have hC_A_nn : 0 ≤ C_A_pert := by rw [hCA_def]; positivity
  have hC_N_nn : 0 ≤ C_N_pert := by rw [hCN_def]; positivity
  intro τ hτ x hx y hy hρ ξ
  let D : ℝ := (1 + |Real.log τ|) * ‖y - x‖
  have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (norm_nonneg _)
  have hD_le_ρ : D ≤ ρ_max := hρ
  let r_fn : Fin 3 → Vec3 → ℝ := fun i z => C.α_exp i z - C.q_exp z
  let wx : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => Real.rpow τ (r_fn i x) * ξ i)
  let wy : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => Real.rpow τ (r_fn i y) * ξ i)
  have hquad_rewrite : ∀ z : Vec3,
      collarNormQuad C τ z ξ =
        (∑ i : Fin 3, ∑ j : Fin 3,
          C.A_sp τ z i j * (Real.rpow τ (r_fn i z) * ξ i) * (Real.rpow τ (r_fn j z) * ξ j)) /
        (C.N_lapse τ z) ^ 2 := by
    intro z
    unfold collarNormQuad
    have hq_pos : 0 < Real.rpow τ (2 * C.q_exp z) := Real.rpow_pos_of_pos hτ.1 _
    have hnum : ∑ i : Fin 3, ∑ j : Fin 3,
        Real.rpow τ (C.α_exp i z + C.α_exp j z) * C.A_sp τ z i j * ξ i * ξ j =
        Real.rpow τ (2 * C.q_exp z) *
          ∑ i : Fin 3, ∑ j : Fin 3,
            C.A_sp τ z i j * (Real.rpow τ (r_fn i z) * ξ i) * (Real.rpow τ (r_fn j z) * ξ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr_eq : Real.rpow τ (2 * C.q_exp z) * Real.rpow τ (r_fn i z) * Real.rpow τ (r_fn j z) =
          Real.rpow τ (C.α_exp i z + C.α_exp j z) := by
        simp only [real_rpow_eq_pow]
        rw [← Real.rpow_add hτ.1, ← Real.rpow_add hτ.1]
        congr 1; dsimp [r_fn]; ring
      calc Real.rpow τ (C.α_exp i z + C.α_exp j z) * C.A_sp τ z i j * ξ i * ξ j
          = (Real.rpow τ (2 * C.q_exp z) * Real.rpow τ (r_fn i z) * Real.rpow τ (r_fn j z)) *
              C.A_sp τ z i j * ξ i * ξ j := by rw [hr_eq]
        _ = Real.rpow τ (2 * C.q_exp z) *
              (C.A_sp τ z i j * (Real.rpow τ (r_fn i z) * ξ i) * (Real.rpow τ (r_fn j z) * ξ j)) := by
            ring
    rw [hnum, mul_div_mul_left _ _ hq_pos.ne']
  have hQx : collarNormQuad C τ x ξ =
      (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * wx i * wx j) / (C.N_lapse τ x) ^ 2 :=
    hquad_rewrite x
  have hQy : collarNormQuad C τ y ξ =
      (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * wy i * wy j) / (C.N_lapse τ y) ^ 2 :=
    hquad_rewrite y
  -- Bound ‖wy - wx‖ ≤ 4 L_exp D ‖wx‖ and ‖wy‖ ≤ 2 ‖wx‖
  have hwy_wx_comp : ∀ i : Fin 3, |wy i - wx i| ≤ (4 * L_exp * D) * |wx i| := by
    intro i
    let s_i : ℝ := (r_fn i y - r_fn i x) * Real.log τ
    have hr_diff : |r_fn i y - r_fn i x| ≤ 2 * L_exp * ‖y - x‖ := by
      dsimp [r_fn]
      have h1 := (hexp_lip y hy x hx).2 i
      have h2 := (hexp_lip y hy x hx).1
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2]
    have hs_abs : |s_i| ≤ 2 * L_exp * D := by
      dsimp [s_i, D]
      rw [abs_mul]
      calc |r_fn i y - r_fn i x| * |Real.log τ|
          ≤ (2 * L_exp * ‖y - x‖) * (1 + |Real.log τ|) :=
            mul_le_mul hr_diff (by linarith [abs_nonneg (Real.log τ)]) (abs_nonneg _) (by positivity)
        _ = 2 * L_exp * ((1 + |Real.log τ|) * ‖y - x‖) := by ring
    have hs_half : |s_i| ≤ 1 / 2 := by
      have hρ_le : ρ_max ≤ 1 / (8 * L_exp) := hρ_le_exp
      have h1 : 2 * L_exp * D ≤ 2 * L_exp * (1 / (8 * L_exp)) :=
        mul_le_mul_of_nonneg_left (hD_le_ρ.trans hρ_le) (by positivity)
      have h2 : 2 * L_exp * (1 / (8 * L_exp)) = 1 / 4 := by field_simp [hL_exp_pos.ne']; ring
      linarith
    have hwy_eq : wy i = Real.exp s_i * wx i := by
      dsimp [wy, wx, s_i]
      have hrp : Real.rpow τ (r_fn i y) = Real.rpow τ (r_fn i y - r_fn i x) * Real.rpow τ (r_fn i x) := by
        simp only [real_rpow_eq_pow]; rw [← Real.rpow_add hτ.1]; congr 1; ring
      simp only [real_rpow_eq_pow] at hrp ⊢
      rw [hrp, Real.rpow_def_of_pos hτ.1]
      have hexp_comm : Real.exp (Real.log τ * (r_fn i y - r_fn i x)) =
          Real.exp ((r_fn i y - r_fn i x) * Real.log τ) := by congr 1; ring
      rw [hexp_comm]; ring
    rw [hwy_eq]
    have hsub : Real.exp s_i * wx i - wx i = (Real.exp s_i - 1) * wx i := by ring
    rw [hsub, abs_mul]
    have hexp_bd := (abs_exp_sub_one_le_two_abs hs_half).trans
      (mul_le_mul_of_nonneg_left hs_abs (by norm_num))
    calc |Real.exp s_i - 1| * |wx i|
        ≤ (2 * (2 * L_exp * D)) * |wx i| := mul_le_mul_of_nonneg_right hexp_bd (abs_nonneg _)
      _ = (4 * L_exp * D) * |wx i| := by ring
  have hwy_wx_norm : ‖wy - wx‖ ≤ (4 * L_exp * D) * ‖wx‖ := by
    have hnn : 0 ≤ (4 * L_exp * D) * ‖wx‖ := by positivity
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (wy - wx))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := hwy_wx_comp i
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
    simpa [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  have h4LD_le1 : 4 * L_exp * D ≤ 1 := by
    have hρ_le : ρ_max ≤ 1 / (8 * L_exp) := hρ_le_exp
    have h1 : 4 * L_exp * D ≤ 4 * L_exp * (1 / (8 * L_exp)) :=
      mul_le_mul_of_nonneg_left (hD_le_ρ.trans hρ_le) (by positivity)
    have h2 : 4 * L_exp * (1 / (8 * L_exp)) = 1 / 2 := by field_simp [hL_exp_pos.ne']; ring
    linarith
  have hwy_norm : ‖wy‖ ≤ 2 * ‖wx‖ := by
    have htri : ‖wy‖ ≤ ‖wy - wx‖ + ‖wx‖ := by
      have heq : wy = (wy - wx) + wx := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    nlinarith [htri, hwy_wx_norm, h4LD_le1, norm_nonneg wx]
  -- Numerator perturbation: Ay(wy, wy) ≤ (1 + C_A_pert * D) * Ax(wx, wx)
  let Sx : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * wx i * wx j
  let Sy : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * wy i * wy j
  have hSx_lo : lam_min * ‖wx‖ ^ 2 ≤ Sx := (hA_lo τ hτ x hx wx)
  have hSx_nn : 0 ≤ Sx := le_trans (by positivity) hSx_lo
  have hSy_nn : 0 ≤ Sy := le_trans (by positivity) (hA_lo τ hτ y hy wy)
  have hSy_sub_Sx : Sy - Sx =
      (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * (wy - wx) i * wy j) +
      (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * wx i * (wy - wx) j) +
      (∑ i : Fin 3, ∑ j : Fin 3, (C.A_sp τ y - C.A_sp τ x) i j * wx i * wx j) := by
    dsimp [Sy, Sx]
    simp only [Fin.sum_univ_three]
    change _ =
      (C.A_sp τ y 0 0 * (wy 0 - wx 0) * wy 0 + C.A_sp τ y 0 1 * (wy 0 - wx 0) * wy 1 + C.A_sp τ y 0 2 * (wy 0 - wx 0) * wy 2 +
        (C.A_sp τ y 1 0 * (wy 1 - wx 1) * wy 0 + C.A_sp τ y 1 1 * (wy 1 - wx 1) * wy 1 + C.A_sp τ y 1 2 * (wy 1 - wx 1) * wy 2) +
        (C.A_sp τ y 2 0 * (wy 2 - wx 2) * wy 0 + C.A_sp τ y 2 1 * (wy 2 - wx 2) * wy 1 + C.A_sp τ y 2 2 * (wy 2 - wx 2) * wy 2)) +
      (C.A_sp τ y 0 0 * wx 0 * (wy 0 - wx 0) + C.A_sp τ y 0 1 * wx 0 * (wy 1 - wx 1) + C.A_sp τ y 0 2 * wx 0 * (wy 2 - wx 2) +
        (C.A_sp τ y 1 0 * wx 1 * (wy 0 - wx 0) + C.A_sp τ y 1 1 * wx 1 * (wy 1 - wx 1) + C.A_sp τ y 1 2 * wx 1 * (wy 2 - wx 2)) +
        (C.A_sp τ y 2 0 * wx 2 * (wy 0 - wx 0) + C.A_sp τ y 2 1 * wx 2 * (wy 1 - wx 1) + C.A_sp τ y 2 2 * wx 2 * (wy 2 - wx 2))) +
      ((C.A_sp τ y 0 0 - C.A_sp τ x 0 0) * wx 0 * wx 0 + (C.A_sp τ y 0 1 - C.A_sp τ x 0 1) * wx 0 * wx 1 + (C.A_sp τ y 0 2 - C.A_sp τ x 0 2) * wx 0 * wx 2 +
        ((C.A_sp τ y 1 0 - C.A_sp τ x 1 0) * wx 1 * wx 0 + (C.A_sp τ y 1 1 - C.A_sp τ x 1 1) * wx 1 * wx 1 + (C.A_sp τ y 1 2 - C.A_sp τ x 1 2) * wx 1 * wx 2) +
        ((C.A_sp τ y 2 0 - C.A_sp τ x 2 0) * wx 2 * wx 0 + (C.A_sp τ y 2 1 - C.A_sp τ x 2 1) * wx 2 * wx 1 + (C.A_sp τ y 2 2 - C.A_sp τ x 2 2) * wx 2 * wx 2))
    ring
  have hterm1 := matrix3_bilinear_bound (C.A_sp τ y) hB_A_pos.le (hA_entry_bd τ hτ y hy) (wy - wx) wy
  have hterm2 := matrix3_bilinear_bound (C.A_sp τ y) hB_A_pos.le (hA_entry_bd τ hτ y hy) wx (wy - wx)
  have hA_diff_bd : ∀ i j : Fin 3, |(C.A_sp τ y - C.A_sp τ x) i j| ≤ L_coeff * D := by
    intro i j
    have h1 := (hcoeff_lip τ hτ y hy x hx).2 i j
    dsimp [D]; simpa [Matrix.sub_apply, mul_assoc] using h1
  have hterm3 := matrix3_bilinear_bound (C.A_sp τ y - C.A_sp τ x)
    (mul_nonneg hL_coeff_pos.le hD_nn) hA_diff_bd wx wx
  have hSy_le : Sy ≤ (1 + C_A_pert * D) * Sx := by
    have ht1 : ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * (wy - wx) i * wy j ≤
        3 * B_A * (8 * L_exp * D) * ‖wx‖ ^ 2 := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * (wy - wx) i * wy j
          ≤ 3 * B_A * ‖wy - wx‖ * ‖wy‖ := (le_abs_self _).trans hterm1
        _ = 3 * B_A * (‖wy - wx‖ * ‖wy‖) := by ring
        _ ≤ 3 * B_A * (((4 * L_exp * D) * ‖wx‖) * (2 * ‖wx‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hwy_wx_norm hwy_norm (norm_nonneg _) (by positivity)) (by positivity)
        _ = 3 * B_A * (8 * L_exp * D) * ‖wx‖ ^ 2 := by ring
    have ht2 : ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * wx i * (wy - wx) j ≤
        3 * B_A * (4 * L_exp * D) * ‖wx‖ ^ 2 := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ y i j * wx i * (wy - wx) j
          ≤ 3 * B_A * ‖wx‖ * ‖wy - wx‖ := (le_abs_self _).trans hterm2
        _ = 3 * B_A * (‖wx‖ * ‖wy - wx‖) := by ring
        _ ≤ 3 * B_A * (‖wx‖ * ((4 * L_exp * D) * ‖wx‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hwy_wx_norm (norm_nonneg _)) (by positivity)
        _ = 3 * B_A * (4 * L_exp * D) * ‖wx‖ ^ 2 := by ring
    have ht3 : ∑ i : Fin 3, ∑ j : Fin 3, (C.A_sp τ y - C.A_sp τ x) i j * wx i * wx j ≤
        3 * L_coeff * D * ‖wx‖ ^ 2 := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, (C.A_sp τ y - C.A_sp τ x) i j * wx i * wx j
          ≤ 3 * (L_coeff * D) * ‖wx‖ * ‖wx‖ := (le_abs_self _).trans hterm3
        _ = 3 * L_coeff * D * ‖wx‖ ^ 2 := by ring
    have htot_wx : Sy - Sx ≤ ((3 * B_A * (12 * L_exp) + 3 * L_coeff) * D) * ‖wx‖ ^ 2 := by
      linarith [hSy_sub_Sx, ht1, ht2, ht3]
    have hwx_le_Sx : ‖wx‖ ^ 2 ≤ Sx / lam_min := (le_div_iff₀ hlam_min_pos).mpr (by linarith [hSx_lo])
    have htot_Sx : Sy - Sx ≤ (C_A_pert * D) * Sx := by
      calc Sy - Sx ≤ ((3 * B_A * (12 * L_exp) + 3 * L_coeff) * D) * ‖wx‖ ^ 2 := htot_wx
        _ ≤ ((3 * B_A * (12 * L_exp) + 3 * L_coeff) * D) * (Sx / lam_min) :=
            mul_le_mul_of_nonneg_left hwx_le_Sx (by positivity)
        _ = (C_A_pert * D) * Sx := by rw [hCA_def]; ring
    linarith
  -- Denominator perturbation: 1 / Ny^2 ≤ (1 + C_N_pert * D) / Nx^2
  have hNx := hN_bounds τ hτ x hx
  have hNy := hN_bounds τ hτ y hy
  have hNx_pos : 0 < C.N_lapse τ x := lt_of_lt_of_le hN_min_pos hNx.1
  have hNy_pos : 0 < C.N_lapse τ y := lt_of_lt_of_le hN_min_pos hNy.1
  have hN_diff : |C.N_lapse τ x - C.N_lapse τ y| ≤ L_coeff * D := by
    have h1 := (hcoeff_lip τ hτ x hx y hy).1
    dsimp [D]; rw [norm_sub_rev] at h1; linarith
  have hN_ratio : (C.N_lapse τ x) ^ 2 / (C.N_lapse τ y) ^ 2 ≤ 1 + C_N_pert * D := by
    rw [div_le_iff₀ (sq_pos_of_pos hNy_pos)]
    have hsq_diff : (C.N_lapse τ x) ^ 2 - (C.N_lapse τ y) ^ 2 ≤ 2 * N_max * (L_coeff * D) := by
      have hfac : (C.N_lapse τ x) ^ 2 - (C.N_lapse τ y) ^ 2 =
          (C.N_lapse τ x + C.N_lapse τ y) * (C.N_lapse τ x - C.N_lapse τ y) := by ring
      rw [hfac]
      have hsum_le : C.N_lapse τ x + C.N_lapse τ y ≤ 2 * N_max := by linarith [hNx.2, hNy.2]
      have hsub_le : C.N_lapse τ x - C.N_lapse τ y ≤ L_coeff * D := (le_abs_self _).trans hN_diff
      calc (C.N_lapse τ x + C.N_lapse τ y) * (C.N_lapse τ x - C.N_lapse τ y)
          ≤ (C.N_lapse τ x + C.N_lapse τ y) * (L_coeff * D) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ ≤ (2 * N_max) * (L_coeff * D) :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ = 2 * N_max * (L_coeff * D) := by ring
    have hNy_sq_ge : N_min ^ 2 ≤ (C.N_lapse τ y) ^ 2 :=
      pow_le_pow_left₀ hN_min_pos.le hNy.1 2
    have hrhs_ge : 2 * N_max * (L_coeff * D) ≤ C_N_pert * D * (C.N_lapse τ y) ^ 2 := by
      calc 2 * N_max * (L_coeff * D)
          ≤ 4 * N_max * L_coeff * D := by
            have hnn : 0 ≤ N_max * L_coeff * D := mul_nonneg (mul_nonneg hN_max_pos.le hL_coeff_pos.le) hD_nn
            linarith only [hnn]
        _ = (C_N_pert * D) * N_min ^ 2 := by
            rw [hCN_def]; field_simp [hN_min_pos.ne']
        _ ≤ (C_N_pert * D) * (C.N_lapse τ y) ^ 2 :=
            mul_le_mul_of_nonneg_left hNy_sq_ge (mul_nonneg hC_N_nn hD_nn)
        _ = C_N_pert * D * (C.N_lapse τ y) ^ 2 := by ring
    have hgoal_N : (C.N_lapse τ x) ^ 2 ≤ (1 + C_N_pert * D) * (C.N_lapse τ y) ^ 2 := by
      have hexp_rhs : (1 + C_N_pert * D) * (C.N_lapse τ y) ^ 2 =
          (C.N_lapse τ y) ^ 2 + C_N_pert * D * (C.N_lapse τ y) ^ 2 := by ring
      rw [hexp_rhs]
      linarith only [hsq_diff, hrhs_ge]
    exact hgoal_N
  -- Combine Sy / Ny^2 ≤ (1 + C_M * D) * (Sx / Nx^2)
  rw [hQy, hQx]
  have hD_eq : 1 + C_M * (1 + |Real.log τ|) * ‖y - x‖ = 1 + C_M * D := by dsimp [D]; ring
  rw [hD_eq]
  change Sy / (C.N_lapse τ y) ^ 2 ≤ (1 + C_M * D) * (Sx / (C.N_lapse τ x) ^ 2)
  have hprod_le : (1 + C_A_pert * D) * (1 + C_N_pert * D) ≤ 1 + C_M * D := by
    have hDD : D * D ≤ ρ_max * D := mul_le_mul_of_nonneg_right hD_le_ρ hD_nn
    have hterm : (C_A_pert * C_N_pert) * (D * D) ≤ (C_A_pert * C_N_pert) * (ρ_max * D) :=
      mul_le_mul_of_nonneg_left hDD (mul_nonneg hC_A_nn hC_N_nn)
    calc (1 + C_A_pert * D) * (1 + C_N_pert * D)
        = 1 + (C_A_pert + C_N_pert) * D + (C_A_pert * C_N_pert) * (D * D) := by ring
      _ ≤ 1 + (C_A_pert + C_N_pert) * D + (C_A_pert * C_N_pert) * (ρ_max * D) := by
          linarith only [hterm]
      _ ≤ 1 + (C_A_pert + C_N_pert) * D + (C_A_pert * C_N_pert) * (ρ_max * D) + D :=
          le_add_of_nonneg_right hD_nn
      _ = 1 + (C_A_pert + C_N_pert + C_A_pert * C_N_pert * ρ_max + 1) * D := by ring
      _ = 1 + C_M * D := by rw [hCM_def]
  calc Sy / (C.N_lapse τ y) ^ 2
      = (Sy / (C.N_lapse τ x) ^ 2) * ((C.N_lapse τ x) ^ 2 / (C.N_lapse τ y) ^ 2) := by
        field_simp [hNx_pos.ne', hNy_pos.ne']
    _ ≤ (((1 + C_A_pert * D) * Sx) / (C.N_lapse τ x) ^ 2) * (1 + C_N_pert * D) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hSy_le (sq_nonneg _)) hN_ratio
          (div_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
        exact div_nonneg (mul_nonneg (by positivity) hSx_nn) (sq_nonneg _)
    _ = ((1 + C_A_pert * D) * (1 + C_N_pert * D)) * (Sx / (C.N_lapse τ x) ^ 2) := by ring
    _ ≤ (1 + C_M * D) * (Sx / (C.N_lapse τ x) ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_le (div_nonneg hSx_nn (sq_nonneg _))

/-- Existence of a small local sub-ballistic collar box around any `(0, x_star)` with
`x_star ∈ C.U_sp`. -/
theorem exists_localCollarBox4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) {x_star : Vec3} (hx_star : x_star ∈ C.U_sp) :
    Nonempty (LocalCollarBox4 C x_star) := by
  obtain ⟨r_exp, hr_exp_pos, K_exp, hball_exp_U, hq_lip, hα_lip⟩ := C.hexp_locLip x_star hx_star
  obtain ⟨r_cf, hr_cf_pos, T_loc, ⟨hT_loc_pos, hT_loc_le⟩, L_cf, hL_cf_nn, hball_cf_U, hcf_lip⟩ :=
    C.hcoeff_locLogLip x_star hx_star
  obtain ⟨c_pos, hc_pos, hA₀_pd⟩ := C.hA₀_posDef x_star hx_star
  have hN₀_pos : 0 < C.N₀ x_star := C.hN₀_pos x_star hx_star
  have hα0_neg : C.α_exp 0 x_star < 0 := C.hexpanding_first x_star hx_star
  -- Sub-ballistic gap at x_star: max_i (α_i x_star - q x_star) < 1
  let gap_at_star : ℝ :=
    min (1 / 2)
      (min ((1 - (C.α_exp 0 x_star - C.q_exp x_star)) / 2)
        (min ((1 - (C.α_exp 1 x_star - C.q_exp x_star)) / 2)
             ((1 - (C.α_exp 2 x_star - C.q_exp x_star)) / 2)))
  have hgap_pos : 0 < gap_at_star := by
    have h0 := C.hsubballistic x_star hx_star 0
    have h1 := C.hsubballistic x_star hx_star 1
    have h2 := C.hsubballistic x_star hx_star 2
    refine lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  let δ₀ : ℝ := gap_at_star
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let L_exp : ℝ := (K_exp : ℝ) + 1
  have hL_exp_pos : 0 < L_exp := by dsimp [L_exp]; positivity
  let L_coeff : ℝ := L_cf + 1
  have hL_coeff_pos : 0 < L_coeff := by dsimp [L_coeff]; linarith
  -- Use hN_lim and hA_lim at (0, x_star) to get δ_lim > 0 where |N - N₀| < N₀/2 and |A_{ij} - A₀_{ij}| < c_pos / 18
  have hN_ev : ∀ᶠ p : ℝ × Vec3 in nhdsWithin (0, x_star) (Set.Ioo 0 C.T₀ ×ˢ C.U_sp),
      |C.N_lapse p.1 p.2 - C.N₀ x_star| < C.N₀ x_star / 2 := by
    have hlt := Metric.tendsto_nhds.mp (C.hN_lim x_star hx_star) (C.N₀ x_star / 2) (by positivity)
    filter_upwards [hlt] with p hp
    simpa [Real.dist_eq] using hp
  have hA_ev : ∀ᶠ p : ℝ × Vec3 in nhdsWithin (0, x_star) (Set.Ioo 0 C.T₀ ×ˢ C.U_sp),
      ∀ i j : Fin 3, |C.A_sp p.1 p.2 i j - C.A₀ x_star i j| < c_pos / 18 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hlt := Metric.tendsto_nhds.mp (C.hA_lim x_star hx_star i j) (c_pos / 18) (by positivity)
    filter_upwards [hlt] with p hp
    simpa [Real.dist_eq] using hp
  obtain ⟨δ_lim, hδ_lim_pos, hδ_lim_prop⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hN_ev.and hA_ev)
  -- Choose R_star small enough for ball inclusions, Lipschitz exponent bounds, and δ_lim
  let R_star : ℝ :=
    min (min (r_exp / 2) (r_cf / 2))
      (min (δ_lim / 2)
        (min ((-C.α_exp 0 x_star) / (2 * L_exp)) (δ₀ / (4 * L_exp))))
  have hR_pos : 0 < R_star := by
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min ?_ ?_))
    · exact div_pos (by linarith) (by positivity)
    · exact div_pos hgap_pos (by positivity)
  have hcb_sub_exp : Metric.closedBall x_star R_star ⊆ Metric.ball x_star r_exp := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have hle : R_star ≤ r_exp / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hcb_sub_cf : Metric.closedBall x_star R_star ⊆ Metric.ball x_star r_cf := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have hle : R_star ≤ r_cf / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hball_U : Metric.closedBall x_star R_star ⊆ C.U_sp :=
    hcb_sub_exp.trans hball_exp_U
  have hexp_lip : ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
      |C.q_exp x - C.q_exp y| ≤ L_exp * ‖x - y‖ ∧
      ∀ i : Fin 3, |C.α_exp i x - C.α_exp i y| ≤ L_exp * ‖x - y‖ := by
    intro x hx y hy
    have hxe := hcb_sub_exp hx
    have hye := hcb_sub_exp hy
    refine ⟨?_, fun i => ?_⟩
    · have h1 := hq_lip.dist_le_mul x hxe y hye
      rw [Real.dist_eq, dist_eq_norm] at h1
      have hK_le : (K_exp : ℝ) ≤ L_exp := by dsimp [L_exp]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
    · have h1 := (hα_lip i).dist_le_mul x hxe y hye
      rw [Real.dist_eq, dist_eq_norm] at h1
      have hK_le : (K_exp : ℝ) ≤ L_exp := by dsimp [L_exp]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
  let α_neg_max : ℝ := C.α_exp 0 x_star / 2
  have hα_neg : α_neg_max < 0 := by dsimp [α_neg_max]; linarith
  have hα0_bound : ∀ x ∈ Metric.closedBall x_star R_star, C.α_exp 0 x ≤ α_neg_max := by
    intro x hx
    have hlip := (hexp_lip x hx x_star (Metric.mem_closedBall_self hR_pos.le)).2 0
    have hdist : ‖x - x_star‖ ≤ R_star := by simpa [dist_eq_norm] using hx
    have hR_le : R_star ≤ (-C.α_exp 0 x_star) / (2 * L_exp) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hprod : L_exp * ‖x - x_star‖ ≤ (-C.α_exp 0 x_star) / 2 := by
      calc L_exp * ‖x - x_star‖ ≤ L_exp * R_star := mul_le_mul_of_nonneg_left hdist hL_exp_pos.le
        _ ≤ L_exp * ((-C.α_exp 0 x_star) / (2 * L_exp)) :=
            mul_le_mul_of_nonneg_left hR_le hL_exp_pos.le
        _ = (-C.α_exp 0 x_star) / 2 := by field_simp [hL_exp_pos.ne']
    have hhi := (abs_le.mp hlip).2
    dsimp [α_neg_max]; linarith
  have hgap_bound : ∀ x ∈ Metric.closedBall x_star R_star, ∀ i : Fin 3,
      C.α_exp i x - C.q_exp x ≤ 1 - δ₀ := by
    intro x hx i
    have hq_d := (hexp_lip x hx x_star (Metric.mem_closedBall_self hR_pos.le)).1
    have hα_d := (hexp_lip x hx x_star (Metric.mem_closedBall_self hR_pos.le)).2 i
    have hdist : ‖x - x_star‖ ≤ R_star := by simpa [dist_eq_norm] using hx
    have hR_le : R_star ≤ δ₀ / (4 * L_exp) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hprod : L_exp * ‖x - x_star‖ ≤ δ₀ / 4 := by
      calc L_exp * ‖x - x_star‖ ≤ L_exp * R_star := mul_le_mul_of_nonneg_left hdist hL_exp_pos.le
        _ ≤ L_exp * (δ₀ / (4 * L_exp)) := mul_le_mul_of_nonneg_left hR_le hL_exp_pos.le
        _ = δ₀ / 4 := by field_simp [hL_exp_pos.ne']
    have h_star_i : C.α_exp i x_star - C.q_exp x_star ≤ 1 - 2 * δ₀ := by
      fin_cases i
      · change C.α_exp 0 x_star - C.q_exp x_star ≤ 1 - 2 * δ₀
        have : δ₀ ≤ (1 - (C.α_exp 0 x_star - C.q_exp x_star)) / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · change C.α_exp 1 x_star - C.q_exp x_star ≤ 1 - 2 * δ₀
        have : δ₀ ≤ (1 - (C.α_exp 1 x_star - C.q_exp x_star)) / 2 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        linarith
      · change C.α_exp 2 x_star - C.q_exp x_star ≤ 1 - 2 * δ₀
        have : δ₀ ≤ (1 - (C.α_exp 2 x_star - C.q_exp x_star)) / 2 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
    linarith [(abs_le.mp hq_d).1, (abs_le.mp hα_d).2]
  -- Metric bounds constants
  let N_min : ℝ := C.N₀ x_star / 2
  let N_max : ℝ := 3 * C.N₀ x_star / 2
  let lam_min : ℝ := c_pos / 2
  let B_A0 : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |C.A₀ x_star i j|
  have hB_A0_pos : 0 < B_A0 := by
    dsimp [B_A0]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |C.A₀ x_star i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let B_A : ℝ := B_A0 + c_pos
  have hB_A_pos : 0 < B_A := by dsimp [B_A]; positivity
  let lam_max : ℝ := 3 * B_A
  have hN_min_pos : 0 < N_min := by dsimp [N_min]; positivity
  have hlam_min_pos : 0 < lam_min := by dsimp [lam_min]; positivity
  let C_speed : ℝ := N_max / √lam_min
  have hC_speed_pos : 0 < C_speed := div_pos (by dsimp [N_max]; positivity) (Real.sqrt_pos.mpr hlam_min_pos)
  -- Perturbation constants ρ_max and C_M
  let ρ_max : ℝ := min (1 / (8 * L_exp)) (N_min / (2 * L_coeff))
  have hρ_max_pos : 0 < ρ_max := lt_min (by positivity) (by positivity)
  let C_A_pert : ℝ := (3 * B_A * (12 * L_exp) + 3 * L_coeff) / lam_min
  let C_N_pert : ℝ := 4 * N_max * L_coeff / (N_min ^ 2)
  let C_M : ℝ := C_A_pert + C_N_pert + C_A_pert * C_N_pert * ρ_max + 1
  have hC_A_nn : 0 ≤ C_A_pert := by dsimp [C_A_pert]; positivity
  have hC_N_nn : 0 ≤ C_N_pert := by dsimp [C_N_pert]; positivity
  have hC_M_pos : 0 < C_M := by dsimp [C_M]; positivity
  -- Target smallness threshold for (1 + |log τ|) * τ^{δ₀} and τ^{δ₀}
  let target_small : ℝ :=
    min ρ_max (min (1 / (4 * C_M)) (Real.log 2 / (2 * L_exp)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htarget_pos : 0 < target_small :=
    lt_min hρ_max_pos (lt_min (by positivity) (div_pos hlog2_pos (by positivity)))
  let K_log : ℝ := 4 * (C_speed / δ₀) * (1 + 2 / δ₀)
  have hK_log_pos : 0 < K_log := by dsimp [K_log]; positivity
  let T_cand1 : ℝ := min (C.T₀ / 2) (min (1 / 4) (min (T_loc / 2) (δ_lim / 2)))
  have hTc1_pos : 0 < T_cand1 :=
    lt_min (by linarith [C.hT₀_pos]) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  let T_cand2 : ℝ := Real.rpow ((R_star / 16) / (C_speed / δ₀)) (1 / δ₀)
  have hTc2_pos : 0 < T_cand2 :=
    Real.rpow_pos_of_pos (div_pos (by positivity) (div_pos hC_speed_pos hgap_pos)) _
  let T_cand3 : ℝ := Real.rpow (target_small / K_log) (2 / δ₀)
  have hTc3_pos : 0 < T_cand3 :=
    Real.rpow_pos_of_pos (div_pos htarget_pos hK_log_pos) _
  let T₁ : ℝ := min T_cand1 (min T_cand2 T_cand3)
  have hT₁_pos : 0 < T₁ := lt_min hTc1_pos (lt_min hTc2_pos hTc3_pos)
  have hT₁_lt : T₁ < C.T₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith [C.hT₀_pos])
  have hT₁_le_quarter : T₁ ≤ 1 / 4 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT₁_lt_Tloc : T₁ < T_loc :=
    lt_of_le_of_lt ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by linarith)
  -- Verify N and A bounds on (0, T₁] × closedBall x_star R_star
  have hNA_near : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star,
      |C.N_lapse τ x - C.N₀ x_star| < C.N₀ x_star / 2 ∧
      ∀ i j : Fin 3, |C.A_sp τ x i j - C.A₀ x_star i j| < c_pos / 18 := by
    intro τ hτ x hx
    have hmem_prod : (τ, x) ∈ Set.Ioo 0 C.T₀ ×ˢ C.U_sp :=
      ⟨⟨hτ.1, lt_of_le_of_lt hτ.2 hT₁_lt⟩, hball_U hx⟩
    have hdist_τ : dist τ 0 < δ_lim := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
      have hle : T₁ ≤ δ_lim / 2 :=
        (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith [hτ.2]
    have hdist_x : dist x x_star < δ_lim := by
      rw [Metric.mem_closedBall] at hx
      have hle : R_star ≤ δ_lim / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hdist_p : dist (τ, x) (0, x_star) < δ_lim :=
      max_lt hdist_τ hdist_x
    exact hδ_lim_prop ⟨hdist_p, hmem_prod⟩
  have hN_bounds : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star,
      N_min ≤ C.N_lapse τ x ∧ C.N_lapse τ x ≤ N_max := by
    intro τ hτ x hx
    have h := abs_le.mp (hNA_near τ hτ x hx).1.le
    dsimp [N_min, N_max]; constructor <;> linarith
  have hA_entry_bd : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star,
      ∀ i j : Fin 3, |C.A_sp τ x i j| ≤ B_A := by
    intro τ hτ x hx i j
    have h1 := (hNA_near τ hτ x hx).2 i j
    have h2 : |C.A₀ x_star i j| ≤ B_A0 := by
      dsimp [B_A0]
      have h_in : |C.A₀ x_star i j| ≤ ∑ a : Fin 3, ∑ b : Fin 3, |C.A₀ x_star a b| := by
        calc |C.A₀ x_star i j|
            ≤ ∑ b : Fin 3, |C.A₀ x_star i b| :=
              Finset.single_le_sum (f := fun b : Fin 3 => |C.A₀ x_star i b|) (fun b _ => abs_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |C.A₀ x_star a b| :=
              Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, |C.A₀ x_star a b|) (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    have htri : |C.A_sp τ x i j| ≤ |C.A_sp τ x i j - C.A₀ x_star i j| + |C.A₀ x_star i j| := by
      have heq : C.A_sp τ x i j = (C.A_sp τ x i j - C.A₀ x_star i j) + C.A₀ x_star i j := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    dsimp [B_A]; linarith
  have hA_bounds : ∀ τ ∈ Set.Ioc 0 T₁, ∀ x ∈ Metric.closedBall x_star R_star, ∀ ξ : Vec3,
      lam_min * ‖ξ‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j ∧
      ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j ≤ lam_max * ‖ξ‖ ^ 2 := by
    intro τ hτ x hx ξ
    have hdiff_mat : ∀ i j : Fin 3, |(C.A_sp τ x - C.A₀ x_star) i j| ≤ c_pos / 18 :=
      fun i j => ((hNA_near τ hτ x hx).2 i j).le
    have herr := matrix3_bilinear_bound (C.A_sp τ x - C.A₀ x_star) (by positivity) hdiff_mat ξ ξ
    have hsub_eq : (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j) -
        (∑ i : Fin 3, ∑ j : Fin 3, C.A₀ x_star i j * ξ i * ξ j) =
        ∑ i : Fin 3, ∑ j : Fin 3, (C.A_sp τ x - C.A₀ x_star) i j * ξ i * ξ j := by
      simp_rw [← Finset.sum_sub_distrib]; congr 1; ext i; congr 1; ext j
      simp [Matrix.sub_apply]; ring
    rw [← hsub_eq] at herr
    have hpd := hA₀_pd ξ
    have hhi_mat := matrix3_bilinear_bound (C.A_sp τ x) hB_A_pos.le (hA_entry_bd τ hτ x hx) ξ ξ
    refine ⟨?_, ?_⟩
    · have hlo := (abs_le.mp herr).1
      dsimp [lam_min]; nlinarith [hlo, hpd]
    · have hhi := ( le_abs_self (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * ξ i * ξ j) ).trans hhi_mat
      dsimp [lam_max]; nlinarith [hhi]
  have hcoeff_lip : ∀ τ ∈ Set.Ioc 0 T₁,
      ∀ x ∈ Metric.closedBall x_star R_star, ∀ y ∈ Metric.closedBall x_star R_star,
        |C.N_lapse τ x - C.N_lapse τ y| ≤ L_coeff * (1 + |Real.log τ|) * ‖x - y‖ ∧
        ∀ i j : Fin 3, |C.A_sp τ x i j - C.A_sp τ y i j| ≤ L_coeff * (1 + |Real.log τ|) * ‖x - y‖ := by
    intro τ hτ x hx y hy
    have hτ_loc : τ ∈ Set.Ioo 0 T_loc := ⟨hτ.1, lt_of_le_of_lt hτ.2 hT₁_lt_Tloc⟩
    obtain ⟨hN_l, hA_l⟩ := hcf_lip τ hτ_loc x (hcb_sub_cf hx) y (hcb_sub_cf hy)
    have hL_le : L_cf ≤ L_coeff := by dsimp [L_coeff]; linarith
    have hfac_nn : 0 ≤ (1 + |Real.log τ|) * ‖x - y‖ :=
      mul_nonneg (by positivity) (norm_nonneg _)
    refine ⟨?_, fun i j => ?_⟩
    · calc |C.N_lapse τ x - C.N_lapse τ y|
          ≤ L_cf * ((1 + |Real.log τ|) * ‖x - y‖) := by linarith [hN_l]
        _ ≤ L_coeff * ((1 + |Real.log τ|) * ‖x - y‖) := mul_le_mul_of_nonneg_right hL_le hfac_nn
        _ = L_coeff * (1 + |Real.log τ|) * ‖x - y‖ := by ring
    · calc |C.A_sp τ x i j - C.A_sp τ y i j|
          ≤ L_cf * ((1 + |Real.log τ|) * ‖x - y‖) := by linarith [hA_l i j]
        _ ≤ L_coeff * ((1 + |Real.log τ|) * ‖x - y‖) := mul_le_mul_of_nonneg_right hL_le hfac_nn
        _ = L_coeff * (1 + |Real.log τ|) * ‖x - y‖ := by ring
  -- Verify hdrift_small and hlog_rpow_small
  have hdrift_small : (C_speed / δ₀) * Real.rpow T₁ δ₀ ≤ R_star / 16 := by
    have hT_le : T₁ ≤ T_cand2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrpow_le : Real.rpow T₁ δ₀ ≤ Real.rpow T_cand2 δ₀ :=
      Real.rpow_le_rpow hT₁_pos.le hT_le hgap_pos.le
    have hT2_eq : Real.rpow T_cand2 δ₀ = (R_star / 16) / (C_speed / δ₀) := by
      change (((R_star / 16) / (C_speed / δ₀)) ^ (1 / δ₀)) ^ δ₀ = (R_star / 16) / (C_speed / δ₀)
      rw [← Real.rpow_mul (div_nonneg (by positivity) (div_nonneg hC_speed_pos.le hgap_pos.le)),
        one_div_mul_cancel hgap_pos.ne', Real.rpow_one]
    have hcs_pos : 0 < C_speed / δ₀ := div_pos hC_speed_pos hgap_pos
    calc (C_speed / δ₀) * Real.rpow T₁ δ₀
        ≤ (C_speed / δ₀) * ((R_star / 16) / (C_speed / δ₀)) := by
          rw [← hT2_eq]; exact mul_le_mul_of_nonneg_left hrpow_le hcs_pos.le
      _ = R_star / 16 := mul_div_cancel₀ _ hcs_pos.ne'
  have hlog_rpow_small : ∀ τ ∈ Set.Ioc 0 T₁,
      (1 + |Real.log τ|) * (4 * (C_speed / δ₀) * Real.rpow τ δ₀) ≤ target_small := by
    intro τ hτ
    have hτ_le1 : τ ≤ 1 := hτ.2.trans (hT₁_le_quarter.trans (by norm_num))
    have h1 := log_rpow_small_bound hgap_pos hτ.1 hτ_le1
    have hT_le3 : τ ≤ T_cand3 := hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr_le : Real.rpow τ (δ₀ / 2) ≤ Real.rpow T_cand3 (δ₀ / 2) :=
      Real.rpow_le_rpow hτ.1.le hT_le3 (by positivity)
    have hT3_eq : Real.rpow T_cand3 (δ₀ / 2) = target_small / K_log := by
      change ((target_small / K_log) ^ (2 / δ₀)) ^ (δ₀ / 2) = target_small / K_log
      rw [← Real.rpow_mul (div_nonneg htarget_pos.le hK_log_pos.le)]
      have hexp_1 : (2 / δ₀) * (δ₀ / 2) = 1 := by dsimp [δ₀]; field_simp [hgap_pos.ne']
      rw [hexp_1, Real.rpow_one]
    calc (1 + |Real.log τ|) * (4 * (C_speed / δ₀) * Real.rpow τ δ₀)
        = 4 * (C_speed / δ₀) * ((1 + |Real.log τ|) * Real.rpow τ δ₀) := by ring
      _ ≤ 4 * (C_speed / δ₀) * ((1 + 2 / δ₀) * Real.rpow τ (δ₀ / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K_log * Real.rpow τ (δ₀ / 2) := by dsimp [K_log]; ring
      _ ≤ K_log * (target_small / K_log) := by
          rw [← hT3_eq]; exact mul_le_mul_of_nonneg_left hr_le hK_log_pos.le
      _ = target_small := mul_div_cancel₀ _ hK_log_pos.ne'
  have hquad_pert := collarNormQuad_spatial_pert4 C
    (ρ_max := ρ_max) (C_A_pert := C_A_pert) (C_N_pert := C_N_pert) (C_M := C_M)
    hN_min_pos (by dsimp [N_max]; positivity) hlam_min_pos hB_A_pos
    hL_exp_pos hL_coeff_pos (min_le_left _ _) rfl rfl rfl hexp_lip hN_bounds hA_entry_bd
    (fun τ hτ x hx ξ => (hA_bounds τ hτ x hx ξ).1) hcoeff_lip
  exact ⟨{
    T₁ := T₁
    R_star := R_star
    δ₀ := δ₀
    α_neg_max := α_neg_max
    N_min := N_min
    N_max := N_max
    lam_min := lam_min
    lam_max := lam_max
    L_exp := L_exp
    L_coeff := L_coeff
    C_speed := C_speed
    C_M := C_M
    ρ_max := ρ_max
    hT₁_pos := hT₁_pos
    hT₁_lt := hT₁_lt
    hT₁_le_quarter := hT₁_le_quarter
    hR_pos := hR_pos
    hball_U := hball_U
    hδ₀_pos := hgap_pos
    hδ₀_lt1 := hδ₀_lt1
    hα_neg := hα_neg
    hN_min_pos := hN_min_pos
    hlam_min_pos := hlam_min_pos
    hL_exp_pos := hL_exp_pos
    hC_speed_def := rfl
    hC_M_pos := hC_M_pos
    hρ_max_pos := hρ_max_pos
    hN_bounds := hN_bounds
    hA_bounds := hA_bounds
    hα0_bound := hα0_bound
    hgap_bound := hgap_bound
    hexp_lip := hexp_lip
    hcoeff_lip := hcoeff_lip
    hdrift_small := hdrift_small
    hquad_pert := hquad_pert
    hlog_rpow_small := hlog_rpow_small
  }⟩


/-! ### 3. Sub-Ballistic Drift Bounds, Box Confinement, and Homotopy No-Exit -/

lemma rpow_le_rpow_of_le_one_of_ge {τ a b : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hab : a ≤ b) :
    Real.rpow τ b ≤ Real.rpow τ a := by
  simp only [real_rpow_eq_pow, Real.rpow_def_of_pos hτ0]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (Real.log_nonpos hτ0.le hτ1))

/-- Continuous linear map projecting `Vec4` onto its spatial `Vec3` component `spatialProj4`. -/
def spatialProjCLM4 : Vec4 →L[ℝ] Vec3 :=
  (ContinuousLinearMap.snd ℝ ℝ Vec3).comp (joinTimeSpatialCLE4.symm : Vec4 →L[ℝ] ℝ × Vec3)

@[simp] lemma spatialProjCLM4_apply (y : Vec4) : spatialProjCLM4 y = spatialProj4 y := rfl

/-- Continuous linear functional `v ↦ ∑ i : Fin 3, u i * v i` on `Vec3`. -/
def vec3InnerCLM (u : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, u i • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)

lemma vec3InnerCLM_apply (u v : Vec3) :
    vec3InnerCLM u v = ∑ i : Fin 3, u i * v i := by
  simp [vec3InnerCLM]

lemma vec3InnerCLM_self (v : Vec3) :
    vec3InnerCLM v v = ‖v‖ ^ 2 := by
  rw [vec3InnerCLM_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

lemma abs_vec3InnerCLM_le (u v : Vec3) :
    |vec3InnerCLM u v| ≤ ‖u‖ * ‖v‖ := by
  have heq : vec3InnerCLM u v = @inner ℝ Vec3 _ u v := by
    rw [vec3InnerCLM_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [heq]
  exact abs_real_inner_le_norm u v

/-- Pointwise collar velocity bounds for `g`-future-directed timelike tangent vectors inside a
`LocalCollarBox4`: `w 0 < 0`, `collarNormQuad C τ x (spatialProj4 w) < (w 0) ^ 2`, and
`‖spatialProj4 w‖ ≤ B.C_speed * τ ^ (B.δ₀ - 1) * (-w 0)`. -/
lemma collarBox_timelike_velocity_bounds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {p : M} (hp : p ∈ C.chart.source)
    (hτ : (C.chart p) 0 ∈ Set.Ioc 0 B.T₁)
    (hx : spatialProj4 (C.chart p) ∈ Metric.closedBall x_star B.R_star)
    {v : TangentSpace I₄ p}
    (hv_time : g.form p v v < 0) (hv_fut : g.form p (T.field p) v < 0) :
    let w : Vec4 := mvfderiv I₄ C.chart p v
    let τ : ℝ := (C.chart p) 0
    let x : Vec3 := spatialProj4 (C.chart p)
    w 0 < 0 ∧
    collarNormQuad C τ x (spatialProj4 w) < (w 0) ^ 2 ∧
    ‖spatialProj4 w‖ ≤ B.C_speed * Real.rpow τ (B.δ₀ - 1) * (-w 0) := by
  intro w τ x
  obtain ⟨hw0, hsp_lt⟩ := (collar_futureTimelike_iff4 C hp v).mp ⟨hv_time, hv_fut⟩
  change w 0 < 0 at hw0
  change ∑ i : Fin 3, ∑ j : Fin 3,
      Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * w i.succ * w j.succ <
    (Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2) * (w 0) ^ 2 at hsp_lt
  have hNx := B.hN_bounds τ hτ x hx
  have hNx_pos : 0 < C.N_lapse τ x := lt_of_lt_of_le B.hN_min_pos hNx.1
  have hq_pos : 0 < Real.rpow τ (2 * C.q_exp x) := Real.rpow_pos_of_pos hτ.1 _
  have hlap_pos : 0 < Real.rpow τ (2 * C.q_exp x) * (C.N_lapse τ x) ^ 2 :=
    mul_pos hq_pos (sq_pos_of_pos hNx_pos)
  have hquad_lt : collarNormQuad C τ x (spatialProj4 w) < (w 0) ^ 2 := by
    unfold collarNormQuad
    rw [div_lt_iff₀ hlap_pos, mul_comm]
    exact hsp_lt
  let u_sp : Vec3 :=
    WithLp.toLp 2 (fun i : Fin 3 => Real.rpow τ (C.α_exp i x - C.q_exp x) * w i.succ)
  have hsum_eq : ∑ i : Fin 3, ∑ j : Fin 3,
      Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * w i.succ * w j.succ =
      Real.rpow τ (2 * C.q_exp x) *
        ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * u_sp i * u_sp j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [u_sp]
    have hrp : Real.rpow τ (2 * C.q_exp x) * Real.rpow τ (C.α_exp i x - C.q_exp x) *
        Real.rpow τ (C.α_exp j x - C.q_exp x) = Real.rpow τ (C.α_exp i x + C.α_exp j x) := by
      simp only [real_rpow_eq_pow]
      rw [← Real.rpow_add hτ.1, ← Real.rpow_add hτ.1]
      congr 1; ring
    calc Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * w i.succ * w j.succ
        = (Real.rpow τ (2 * C.q_exp x) * Real.rpow τ (C.α_exp i x - C.q_exp x) *
            Real.rpow τ (C.α_exp j x - C.q_exp x)) * C.A_sp τ x i j * w i.succ * w j.succ := by
          rw [hrp]
      _ = Real.rpow τ (2 * C.q_exp x) *
            (C.A_sp τ x i j * (Real.rpow τ (C.α_exp i x - C.q_exp x) * w i.succ) *
              (Real.rpow τ (C.α_exp j x - C.q_exp x) * w j.succ)) := by ring
  rw [hsum_eq] at hsp_lt
  have hAu_lt : ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * u_sp i * u_sp j <
      (C.N_lapse τ x) ^ 2 * (w 0) ^ 2 := by
    have hmul : Real.rpow τ (2 * C.q_exp x) *
        (∑ i : Fin 3, ∑ j : Fin 3, C.A_sp τ x i j * u_sp i * u_sp j) <
        Real.rpow τ (2 * C.q_exp x) * ((C.N_lapse τ x) ^ 2 * (w 0) ^ 2) := by
      linarith [hsp_lt]
    exact lt_of_mul_lt_mul_left hmul hq_pos.le
  have hN_sq_le : (C.N_lapse τ x) ^ 2 * (w 0) ^ 2 ≤ B.N_max ^ 2 * (-w 0) ^ 2 := by
    have h1 : (C.N_lapse τ x) ^ 2 ≤ B.N_max ^ 2 := pow_le_pow_left₀ hNx_pos.le hNx.2 2
    have h2 : (w 0) ^ 2 = (-w 0) ^ 2 := by ring
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hu_norm_sq : ‖u_sp‖ ^ 2 ≤ (B.C_speed * (-w 0)) ^ 2 := by
    have hlo := (B.hA_bounds τ hτ x hx u_sp).1
    have h1 : B.lam_min * ‖u_sp‖ ^ 2 ≤ B.N_max ^ 2 * (-w 0) ^ 2 := by linarith
    rw [B.hC_speed_def, mul_pow, div_pow, Real.sq_sqrt B.hlam_min_pos.le]
    rw [div_mul_eq_mul_div, le_div_iff₀ B.hlam_min_pos]
    linarith
  have hτ_le1 : τ ≤ 1 := hτ.2.trans (B.hT₁_le_quarter.trans (by norm_num))
  have hr1_pos : 0 < Real.rpow τ (1 - B.δ₀) := Real.rpow_pos_of_pos hτ.1 _
  have hw_sp_sq : (Real.rpow τ (1 - B.δ₀) * ‖spatialProj4 w‖) ^ 2 ≤ ‖u_sp‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [u_sp, spatialProj4]
    have hexp_le := rpow_le_rpow_of_le_one_of_ge hτ.1 hτ_le1 (B.hgap_bound x hx i)
    have hmul_abs : Real.rpow τ (1 - B.δ₀) * |w i.succ| ≤
        Real.rpow τ (C.α_exp i x - C.q_exp x) * |w i.succ| :=
      mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    have hsq := pow_le_pow_left₀ (by positivity) hmul_abs 2
    simpa [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  have hprod_le : Real.rpow τ (1 - B.δ₀) * ‖spatialProj4 w‖ ≤ B.C_speed * (-w 0) := by
    have hNmax_pos : 0 < B.N_max := lt_of_lt_of_le hNx_pos hNx.2
    have hC_pos : 0 < B.C_speed := by
      rw [B.hC_speed_def]; exact div_pos hNmax_pos (Real.sqrt_pos.mpr B.hlam_min_pos)
    have hnn_r : 0 ≤ B.C_speed * (-w 0) := mul_nonneg hC_pos.le (by linarith)
    have hnn_l : 0 ≤ Real.rpow τ (1 - B.δ₀) * ‖spatialProj4 w‖ :=
      mul_nonneg hr1_pos.le (norm_nonneg _)
    rw [← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
    exact Real.sqrt_le_sqrt (hw_sp_sq.trans hu_norm_sq)
  have hr2_pos : 0 < Real.rpow τ (B.δ₀ - 1) := Real.rpow_pos_of_pos hτ.1 _
  have hr_inv : Real.rpow τ (B.δ₀ - 1) * Real.rpow τ (1 - B.δ₀) = 1 := by
    simp only [real_rpow_eq_pow]
    rw [← Real.rpow_add hτ.1]
    have : (B.δ₀ - 1) + (1 - B.δ₀) = 0 := by ring
    rw [this, Real.rpow_zero]
  refine ⟨hw0, hquad_lt, ?_⟩
  calc ‖spatialProj4 w‖
      = (Real.rpow τ (B.δ₀ - 1) * Real.rpow τ (1 - B.δ₀)) * ‖spatialProj4 w‖ := by
        rw [hr_inv, one_mul]
    _ = Real.rpow τ (B.δ₀ - 1) * (Real.rpow τ (1 - B.δ₀) * ‖spatialProj4 w‖) := by ring
    _ ≤ Real.rpow τ (B.δ₀ - 1) * (B.C_speed * (-w 0)) :=
        mul_le_mul_of_nonneg_left hprod_le hr2_pos.le
    _ = B.C_speed * Real.rpow τ (B.δ₀ - 1) * (-w 0) := by ring

lemma hasDerivAt_chart_comp_curve4
    {X : Type*} [TopologicalSpace X] [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (c : OpenPartialHomeomorph X Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ X)
    {β : ℝ → X} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β) {s : ℝ} (hs : β s ∈ c.source) :
    HasDerivAt (fun u => c (β u)) (mvfderiv I₄ c (β s) (curveVelocity (I := I₄) β s)) s := by
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (c ∘ β) s :=
    (contMDiffAt_of_mem_maximalAtlas hc hs).comp s hβ.contMDiffAt
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (c ∘ β) s := contMDiffAt_iff_contDiffAt.mp hcm
  have hd : HasDerivAt (c ∘ β) (deriv (c ∘ β) s) s :=
    (hcd.differentiableAt (by simp)).hasDerivAt
  have hcomp := mfderiv_comp s
    ((contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp))
    (hβ.contMDiffAt.mdifferentiableAt (by simp))
  have hvel : mvfderiv I₄ c (β s) (curveVelocity (I := I₄) β s) = deriv (c ∘ β) s := by
    have h1 : mfderiv I₄ I₄ c (β s) (curveVelocity (I := I₄) β s) =
        mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ β) s (1 : ℝ) := by
      dsimp [curveVelocity]
      rw [hcomp]
      rfl
    unfold mvfderiv
    change mfderiv I₄ I₄ c (β s) (curveVelocity (I := I₄) β s) = _
    rw [h1, mfderiv_eq_fderiv]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt.hasDerivAt.deriv
  rw [hvel]
  exact hd

/-- Monotonicity of `τ` and sub-ballistic spatial drift bound along any smooth `g`-future-timelike
curve segment inside `B`. -/
lemma collarBox_curve_step_bounds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {β : ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β)
    {s_a s_b : ℝ} (hs_ab : s_a ≤ s_b)
    (hsrc : ∀ s ∈ Set.Icc s_a s_b, β s ∈ C.chart.source)
    (hτ_box : ∀ s ∈ Set.Icc s_a s_b, (C.chart (β s)) 0 ∈ Set.Ioc 0 B.T₁)
    (hx_box : ∀ s ∈ Set.Icc s_a s_b,
      spatialProj4 (C.chart (β s)) ∈ Metric.closedBall x_star B.R_star)
    (hcausal : ∀ s ∈ Set.Icc s_a s_b,
      g.form (β s) (curveVelocity (I := I₄) β s) (curveVelocity (I := I₄) β s) < 0 ∧
      g.form (β s) (T.field (β s)) (curveVelocity (I := I₄) β s) < 0) :
    (C.chart (β s_b)) 0 ≤ (C.chart (β s_a)) 0 ∧
    (s_a < s_b → (C.chart (β s_b)) 0 < (C.chart (β s_a)) 0) ∧
    ‖spatialProj4 (C.chart (β s_b)) - spatialProj4 (C.chart (β s_a))‖ ≤
      (B.C_speed / B.δ₀) *
        (Real.rpow ((C.chart (β s_a)) 0) B.δ₀ - Real.rpow ((C.chart (β s_b)) 0) B.δ₀) := by
  let Y : ℝ → Vec4 := fun s => C.chart (β s)
  let τ_fn : ℝ → ℝ := fun s => Y s 0
  let X_fn : ℝ → Vec3 := fun s => spatialProj4 (Y s)
  let w : ℝ → Vec4 := fun s => mvfderiv I₄ C.chart (β s) (curveVelocity (I := I₄) β s)
  have hdY : ∀ s ∈ Set.Icc s_a s_b, HasDerivAt Y (w s) s := fun s hs =>
    hasDerivAt_chart_comp_curve4 C.chart C.chart_mem hβ (hsrc s hs)
  have hdτ : ∀ s ∈ Set.Icc s_a s_b, HasDerivAt τ_fn (w s 0) s := fun s hs =>
    (coordCLM4 0).hasFDerivAt.comp_hasDerivAt s (hdY s hs)
  have hdX : ∀ s ∈ Set.Icc s_a s_b, HasDerivAt X_fn (spatialProj4 (w s)) s := fun s hs =>
    spatialProjCLM4.hasFDerivAt.comp_hasDerivAt s (hdY s hs)
  have hw_bds : ∀ s ∈ Set.Icc s_a s_b,
      w s 0 < 0 ∧
      ‖spatialProj4 (w s)‖ ≤ B.C_speed * Real.rpow (τ_fn s) (B.δ₀ - 1) * (-w s 0) := by
    intro s hs
    obtain ⟨h1, _, h3⟩ := collarBox_timelike_velocity_bounds4 B (hsrc s hs)
      (hτ_box s hs) (hx_box s hs) (hcausal s hs).1 (hcausal s hs).2
    exact ⟨h1, h3⟩
  have hτ_strict : StrictAntiOn τ_fn (Set.Icc s_a s_b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s_a s_b)
      (fun s hs => (hdτ s hs).continuousAt.continuousWithinAt)
      (fun s hs => ?_)
    rw [(hdτ s (interior_subset hs)).deriv]
    exact (hw_bds s (interior_subset hs)).1
  have hτ_le : τ_fn s_b ≤ τ_fn s_a :=
    hτ_strict.antitoneOn ⟨le_rfl, hs_ab⟩ ⟨hs_ab, le_rfl⟩ hs_ab
  have hτ_lt : s_a < s_b → τ_fn s_b < τ_fn s_a := fun hlt =>
    hτ_strict ⟨le_rfl, hs_ab⟩ ⟨hs_ab, le_rfl⟩ hlt
  have hproj_bound : ∀ u : Vec3, ‖u‖ ≤ 1 →
      vec3InnerCLM u (X_fn s_b - X_fn s_a) ≤
        (B.C_speed / B.δ₀) * (Real.rpow (τ_fn s_a) B.δ₀ - Real.rpow (τ_fn s_b) B.δ₀) := by
    intro u hu_norm
    let φ : ℝ → ℝ := fun s =>
      vec3InnerCLM u (X_fn s - X_fn s_a) + (B.C_speed / B.δ₀) * Real.rpow (τ_fn s) B.δ₀
    have hdφ : ∀ s ∈ Set.Icc s_a s_b,
        HasDerivAt φ
          (vec3InnerCLM u (spatialProj4 (w s)) +
            (B.C_speed / B.δ₀) * (w s 0 * B.δ₀ * (τ_fn s) ^ (B.δ₀ - 1))) s := by
      intro s hs
      have h1 : HasDerivAt (fun r => vec3InnerCLM u (X_fn r - X_fn s_a))
          (vec3InnerCLM u (spatialProj4 (w s))) s :=
        (vec3InnerCLM u).hasFDerivAt.comp_hasDerivAt s ((hdX s hs).sub_const (X_fn s_a))
      have hτ_pos : 0 < τ_fn s := (hτ_box s hs).1
      have h2 := (Real.hasDerivAt_rpow_const (p := B.δ₀) (Or.inl hτ_pos.ne')).comp s (hdτ s hs)
      have h3 := h2.const_mul (B.C_speed / B.δ₀)
      have hsum := h1.add h3
      have hval_eq : vec3InnerCLM u (spatialProj4 (w s)) +
          (B.C_speed / B.δ₀) * (B.δ₀ * (τ_fn s) ^ (B.δ₀ - 1) * w s 0) =
          vec3InnerCLM u (spatialProj4 (w s)) +
            (B.C_speed / B.δ₀) * (w s 0 * B.δ₀ * (τ_fn s) ^ (B.δ₀ - 1)) := by ring
      rw [hval_eq] at hsum
      exact hsum
    have hφ_anti : AntitoneOn φ (Set.Icc s_a s_b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s_a s_b)
        (fun s hs => (hdφ s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hdφ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hs_Icc := interior_subset hs
      rw [(hdφ s hs_Icc).deriv]
      have hpair_le : vec3InnerCLM u (spatialProj4 (w s)) ≤ ‖spatialProj4 (w s)‖ := by
        calc vec3InnerCLM u (spatialProj4 (w s))
            ≤ |vec3InnerCLM u (spatialProj4 (w s))| := le_abs_self _
          _ ≤ ‖u‖ * ‖spatialProj4 (w s)‖ := abs_vec3InnerCLM_le u _
          _ ≤ 1 * ‖spatialProj4 (w s)‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)
          _ = ‖spatialProj4 (w s)‖ := one_mul _
      have hw_sp := (hw_bds s hs_Icc).2
      simp only [real_rpow_eq_pow] at hw_sp
      have hsimp : (B.C_speed / B.δ₀) * (w s 0 * B.δ₀ * (τ_fn s) ^ (B.δ₀ - 1)) =
          -(B.C_speed * (τ_fn s) ^ (B.δ₀ - 1) * (-w s 0)) := by
        have hne : B.δ₀ ≠ 0 := B.hδ₀_pos.ne'
        field_simp [hne]
      rw [hsimp]
      linarith
    have h_ab := hφ_anti ⟨le_rfl, hs_ab⟩ ⟨hs_ab, le_rfl⟩ hs_ab
    dsimp [φ] at h_ab
    rw [sub_self, map_zero, zero_add] at h_ab
    simp only [real_rpow_eq_pow] at h_ab ⊢
    linarith
  refine ⟨hτ_le, hτ_lt, ?_⟩
  let ΔX : Vec3 := X_fn s_b - X_fn s_a
  by_cases h0 : ΔX = 0
  · change ‖ΔX‖ ≤ _
    rw [h0, norm_zero]
    have hNb := B.hN_bounds (τ_fn s_a) (hτ_box s_a ⟨le_rfl, hs_ab⟩) (X_fn s_a) (hx_box s_a ⟨le_rfl, hs_ab⟩)
    have hN_pos : 0 < B.N_max := lt_of_lt_of_le B.hN_min_pos (hNb.1.trans hNb.2)
    have hC_pos : 0 < B.C_speed := by
      rw [B.hC_speed_def]; exact div_pos hN_pos (Real.sqrt_pos.mpr B.hlam_min_pos)
    have hr_le : Real.rpow (τ_fn s_b) B.δ₀ ≤ Real.rpow (τ_fn s_a) B.δ₀ :=
      Real.rpow_le_rpow (hτ_box s_b ⟨hs_ab, le_rfl⟩).1.le hτ_le B.hδ₀_pos.le
    exact mul_nonneg (div_nonneg hC_pos.le B.hδ₀_pos.le) (sub_nonneg.mpr hr_le)
  · have hnorm_pos : 0 < ‖ΔX‖ := norm_pos_iff.mpr h0
    let u : Vec3 := ‖ΔX‖⁻¹ • ΔX
    have hu_norm : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    have hval : vec3InnerCLM u ΔX = ‖ΔX‖ := by
      dsimp [u]
      rw [vec3InnerCLM_apply]
      have hpull : ∑ i : Fin 3, (‖ΔX‖⁻¹ • ΔX) i * ΔX i = ‖ΔX‖⁻¹ * ∑ i : Fin 3, ΔX i * ΔX i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      rw [hpull, ← vec3InnerCLM_apply, vec3InnerCLM_self]
      field_simp [hnorm_pos.ne']
    have hbd := hproj_bound u hu_norm
    change vec3InnerCLM u ΔX ≤ _ at hbd
    rwa [hval] at hbd

/-- **Local Box Future Confinement (`collarBox_future_curve_confined4`):**
In a Hausdorff manifold `M`, every smooth `g`-future-timelike curve `β : ℝ → M` starting at
`β 0 ∈ C.chart.source` with `(C.chart (β 0)) 0 ∈ (0, B.T₁)` and
`spatialProj4 (C.chart (β 0)) ∈ ball x_star r₀` (where `r₀ + B.R_star / 16 ≤ 3 * B.R_star / 4`)
remains inside `B.openBox` across `[0, 1]`, with strictly decreasing `τ` and spatial drift bounded
by `r₀ + B.R_star / 16`. -/
theorem collarBox_future_curve_confined4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {β : ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β)
    {r₀ : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_hi : r₀ + B.R_star / 16 ≤ 3 * B.R_star / 4)
    (h0_src : β 0 ∈ C.chart.source)
    (h0_τ : (C.chart (β 0)) 0 ∈ Set.Ioo 0 B.T₁)
    (h0_x : spatialProj4 (C.chart (β 0)) ∈ Metric.ball x_star r₀)
    (hcausal : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g.form (β s) (curveVelocity (I := I₄) β s) (curveVelocity (I := I₄) β s) < 0 ∧
      g.form (β s) (T.field (β s)) (curveVelocity (I := I₄) β s) < 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      β s ∈ B.openBox ∧
      (C.chart (β 1)) 0 ≤ (C.chart (β s)) 0 ∧
      (C.chart (β s)) 0 ≤ (C.chart (β 0)) 0 ∧
      spatialProj4 (C.chart (β s)) ∈ Metric.ball x_star (r₀ + B.R_star / 16) := by
  let τ₀ : ℝ := (C.chart (β 0)) 0
  let x₀ : Vec3 := spatialProj4 (C.chart (β 0))
  let r_init : ℝ := ‖x₀ - x_star‖
  have hr_init_lt : r_init < r₀ := by simpa [r_init, x₀, Metric.mem_ball, dist_eq_norm] using h0_x
  have hβ0_open : β 0 ∈ B.openBox := by
    refine ⟨h0_src, h0_τ, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have : 0 < B.R_star := B.hR_pos
    linarith [hr_init_lt, hr₀_hi]
  let S_in : Set ℝ :=
    {s ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) s, β u ∈ B.openBox}
  have h_on_prefix : ∀ s ∈ S_in, ∀ u ∈ Set.Icc (0 : ℝ) s,
      (C.chart (β u)) 0 ≤ τ₀ ∧
      ‖spatialProj4 (C.chart (β u)) - x_star‖ ≤ r_init + B.R_star / 16 := by
    intro s hs u hu
    have hu_Icc01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs.1.2⟩
    have hstep := collarBox_curve_step_bounds4 B hβ hu.1
      (fun r hr => (hs.2 r ⟨hr.1, hr.2.trans hu.2⟩).1)
      (fun r hr => ⟨(hs.2 r ⟨hr.1, hr.2.trans hu.2⟩).2.1.1,
        (hs.2 r ⟨hr.1, hr.2.trans hu.2⟩).2.1.2.le⟩)
      (fun r hr => Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [B.hR_pos])
          (hs.2 r ⟨hr.1, hr.2.trans hu.2⟩).2.2))
      (fun r hr => hcausal r ⟨hr.1, hr.2.trans hu_Icc01.2⟩)
    have hτ_u_pos : 0 < (C.chart (β u)) 0 := (hs.2 u hu).2.1.1
    have hdr_u : (B.C_speed / B.δ₀) *
        (Real.rpow τ₀ B.δ₀ - Real.rpow ((C.chart (β u)) 0) B.δ₀) ≤ B.R_star / 16 := by
      have hNb := B.hN_bounds τ₀ ⟨h0_τ.1, h0_τ.2.le⟩ x₀
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) h0_x))
      have hN_pos : 0 < B.N_max := lt_of_lt_of_le B.hN_min_pos (hNb.1.trans hNb.2)
      have hC_pos : 0 < B.C_speed := by
        rw [B.hC_speed_def]; exact div_pos hN_pos (Real.sqrt_pos.mpr B.hlam_min_pos)
      have hr_nn : 0 ≤ Real.rpow ((C.chart (β u)) 0) B.δ₀ := Real.rpow_nonneg hτ_u_pos.le _
      have hr_le : Real.rpow τ₀ B.δ₀ ≤ Real.rpow B.T₁ B.δ₀ :=
        Real.rpow_le_rpow h0_τ.1.le h0_τ.2.le B.hδ₀_pos.le
      calc (B.C_speed / B.δ₀) * (Real.rpow τ₀ B.δ₀ - Real.rpow ((C.chart (β u)) 0) B.δ₀)
          ≤ (B.C_speed / B.δ₀) * Real.rpow τ₀ B.δ₀ :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hC_pos.le B.hδ₀_pos.le)
        _ ≤ (B.C_speed / B.δ₀) * Real.rpow B.T₁ B.δ₀ :=
            mul_le_mul_of_nonneg_left hr_le (div_nonneg hC_pos.le B.hδ₀_pos.le)
        _ ≤ B.R_star / 16 := B.hdrift_small
    have htri : ‖spatialProj4 (C.chart (β u)) - x_star‖ ≤
        ‖spatialProj4 (C.chart (β u)) - x₀‖ + ‖x₀ - x_star‖ := by
      have heq : spatialProj4 (C.chart (β u)) - x_star =
          (spatialProj4 (C.chart (β u)) - x₀) + (x₀ - x_star) := by abel
      rw [heq]; exact norm_add_le _ _
    exact ⟨hstep.1, by dsimp [r_init]; linarith [htri, hstep.2.2, hdr_u]⟩
  have h1_mem : (1 : ℝ) ∈ S_in := by
    by_contra h1_not
    let B_out : Set ℝ := Set.Icc (0 : ℝ) 1 \ S_in
    have hB_ne : B_out.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1_not⟩
    have hB_bdd : BddBelow B_out := ⟨0, fun s hs => hs.1.1⟩
    let s_star : ℝ := sInf B_out
    have hs_star_Icc : s_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csInf hB_ne fun s hs => hs.1.1, (csInf_le hB_bdd ⟨⟨zero_le_one, le_rfl⟩, h1_not⟩).trans le_rfl⟩
    have hU_open : IsOpen (β ⁻¹' B.openBox) := B.isOpen_openBox.preimage hβ.continuous
    have h_lt_in : ∀ u ∈ Set.Ico (0 : ℝ) s_star, u ∈ S_in := by
      intro u ⟨hu0, hus⟩
      by_contra hu_not
      exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨hu0, hus.le.trans hs_star_Icc.2⟩, hu_not⟩) hus
    have hs_star_pos : 0 < s_star := by
      obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open 0 hβ0_open
      by_contra hle0
      have heq0 : s_star = 0 := le_antisymm (not_lt.mp hle0) hs_star_Icc.1
      obtain ⟨s_b, hs_b_mem, hs_b_lt⟩ := (csInf_lt_iff hB_bdd hB_ne).mp
        (by rw [heq0]; linarith : s_star < δ / 2)
      refine hs_b_mem.2 ⟨hs_b_mem.1, fun u hu => hball_U ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, hs_b_lt]
    let s_seq : ℕ → ℝ := fun k => s_star * (1 - 1 / ((k : ℝ) + 2))
    have hs_seq_Ico : ∀ k : ℕ, s_seq k ∈ Set.Ico (0 : ℝ) s_star := by
      intro k
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk2
      refine ⟨mul_nonneg hs_star_pos.le (by linarith), ?_⟩
      dsimp [s_seq]; nlinarith
    have hs_seq_mono : Monotone s_seq := by
      intro k m hkm; dsimp [s_seq]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hle : (k : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkm 2
      have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := one_div_le_one_div_of_le hk_pos hle
      exact mul_le_mul_of_nonneg_left (by linarith) hs_star_pos.le
    have hs_seq_tendsto : Tendsto s_seq atTop (nhds s_star) := by
      have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
        have heq_inv : (fun k : ℕ => 1 / ((k : ℝ) + 2)) =
            (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
          ext k; dsimp [Function.comp]; congr 1; push_cast; ring
        rw [heq_inv]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have h1 : Tendsto s_seq atTop (nhds (s_star * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
      have hlim_eq : s_star * (1 - (0 : ℝ)) = s_star := by ring
      rwa [hlim_eq] at h1
    let τ_seq : ℕ → ℝ := fun k => (C.chart (β (s_seq k))) 0
    let x_seq : ℕ → Vec3 := fun k => spatialProj4 (C.chart (β (s_seq k)))
    have hseq_step : ∀ {k m : ℕ}, k ≤ m →
        τ_seq m ≤ τ_seq k ∧
        ‖x_seq m - x_seq k‖ ≤
          (B.C_speed / B.δ₀) * (Real.rpow (τ_seq k) B.δ₀ - Real.rpow (τ_seq m) B.δ₀) := by
      intro k m hkm
      have hsm_in : s_seq m ∈ S_in := h_lt_in (s_seq m) (hs_seq_Ico m)
      have hkm_s : s_seq k ≤ s_seq m := hs_seq_mono hkm
      have hsk_0 : 0 ≤ s_seq k := (hs_seq_Ico k).1
      have hsm_1 : s_seq m ≤ 1 := hsm_in.1.2
      have hst := collarBox_curve_step_bounds4 B hβ hkm_s
        (fun r hr => (hsm_in.2 r ⟨hsk_0.trans hr.1, hr.2⟩).1)
        (fun r hr => ⟨(hsm_in.2 r ⟨hsk_0.trans hr.1, hr.2⟩).2.1.1,
          (hsm_in.2 r ⟨hsk_0.trans hr.1, hr.2⟩).2.1.2.le⟩)
        (fun r hr => Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [B.hR_pos])
            (hsm_in.2 r ⟨hsk_0.trans hr.1, hr.2⟩).2.2))
        (fun r hr => hcausal r ⟨hsk_0.trans hr.1, hr.2.trans hsm_1⟩)
      exact ⟨hst.1, hst.2.2⟩
    have hτ_anti : Antitone τ_seq := fun _ _ hkm => (hseq_step hkm).1
    have hτ_pos_seq : ∀ k : ℕ, 0 < τ_seq k := fun k =>
      ((h_lt_in (s_seq k) (hs_seq_Ico k)).2 (s_seq k) ⟨(hs_seq_Ico k).1, le_rfl⟩).2.1.1
    have hτ_bdd : BddBelow (Set.range τ_seq) := by
      refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩; exact (hτ_pos_seq k).le
    let τ_lim : ℝ := ⨅ k : ℕ, τ_seq k
    have hτ_tendsto : Tendsto τ_seq atTop (nhds τ_lim) :=
      tendsto_atTop_ciInf hτ_anti hτ_bdd
    have hτ_lim_nn : 0 ≤ τ_lim := le_ciInf fun k => (hτ_pos_seq k).le
    have hτ_lim_le : τ_lim ≤ τ₀ :=
      (ciInf_le hτ_bdd 0).trans (h_on_prefix (s_seq 0) (h_lt_in _ (hs_seq_Ico 0)) (s_seq 0)
        ⟨(hs_seq_Ico 0).1, le_rfl⟩).1
    let Ψ : ℝ → ℝ := fun r => (B.C_speed / B.δ₀) * Real.rpow r B.δ₀
    have hΨ_tendsto : Tendsto (fun k : ℕ => Ψ (τ_seq k)) atTop (nhds (Ψ τ_lim)) := by
      have hcont' : ContinuousAt Ψ τ_lim := by
        unfold Ψ; simp only [real_rpow_eq_pow]
        exact continuousAt_const.mul (Real.continuousAt_rpow_const τ_lim B.δ₀ (Or.inr B.hδ₀_pos.le))
      exact hcont'.tendsto.comp hτ_tendsto
    have hΨ_cauchy : CauchySeq (fun k : ℕ => Ψ (τ_seq k)) := hΨ_tendsto.cauchySeq
    have hx_cauchy : CauchySeq x_seq := by
      rw [Metric.cauchySeq_iff] at hΨ_cauchy ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hΨ_cauchy ε hε
      refine ⟨N, fun k hk m hm => ?_⟩
      have hNb := B.hN_bounds τ₀ ⟨h0_τ.1, h0_τ.2.le⟩ x₀
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) h0_x))
      have hN_pos : 0 < B.N_max := lt_of_lt_of_le B.hN_min_pos (hNb.1.trans hNb.2)
      have hC_pos : 0 < B.C_speed := by
        rw [B.hC_speed_def]; exact div_pos hN_pos (Real.sqrt_pos.mpr B.hlam_min_pos)
      rcases le_total k m with hkm | hmk
      · have hst := (hseq_step hkm).2
        have hΨ_ge : Ψ (τ_seq m) ≤ Ψ (τ_seq k) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hτ_pos_seq m).le (hseq_step hkm).1 B.hδ₀_pos.le)
            (div_nonneg hC_pos.le B.hδ₀_pos.le)
        rw [dist_comm, dist_eq_norm]
        have hd_Ψ := hN k hk m hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hΨ_ge)] at hd_Ψ
        dsimp [Ψ] at hd_Ψ; simp only [real_rpow_eq_pow] at hst hd_Ψ; rw [← mul_sub] at hd_Ψ; linarith
      · have hst := (hseq_step hmk).2
        have hΨ_ge : Ψ (τ_seq k) ≤ Ψ (τ_seq m) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hτ_pos_seq k).le (hseq_step hmk).1 B.hδ₀_pos.le)
            (div_nonneg hC_pos.le B.hδ₀_pos.le)
        rw [dist_eq_norm]
        have hd_Ψ := hN m hm k hk
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hΨ_ge)] at hd_Ψ
        dsimp [Ψ] at hd_Ψ; simp only [real_rpow_eq_pow] at hst hd_Ψ; rw [← mul_sub] at hd_Ψ; linarith
    obtain ⟨x_lim, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hx_seq_cb : ∀ k : ℕ, x_seq k ∈ Metric.closedBall x_star (r_init + B.R_star / 16) := by
      intro k; rw [Metric.mem_closedBall, dist_eq_norm]
      exact (h_on_prefix (s_seq k) (h_lt_in _ (hs_seq_Ico k)) (s_seq k)
        ⟨(hs_seq_Ico k).1, le_rfl⟩).2
    have hx_lim_cb : x_lim ∈ Metric.closedBall x_star (r_init + B.R_star / 16) :=
      Metric.isClosed_closedBall.mem_of_tendsto hx_tendsto (Filter.Eventually.of_forall hx_seq_cb)
    have hx_lim_norm : ‖x_lim - x_star‖ < 3 * B.R_star / 4 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx_lim_cb
      linarith [hx_lim_cb, hr_init_lt, hr₀_hi]
    have hx_lim_U : x_lim ∈ C.U_sp :=
      B.hball_U (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hx_lim_norm, B.hR_pos])
    let y_seq : ℕ → Vec4 := fun k => C.chart (β (s_seq k))
    have hy_seq_tgt : ∀ k : ℕ, y_seq k ∈ C.chart.target := fun k =>
      C.chart.map_source ((h_lt_in _ (hs_seq_Ico k)).2 (s_seq k) ⟨(hs_seq_Ico k).1, le_rfl⟩).1
    have hβ_seq_tendsto : Tendsto (fun k : ℕ => C.chart.symm (y_seq k)) atTop (nhds (β s_star)) := by
      have heq : (fun k : ℕ => C.chart.symm (y_seq k)) = fun k : ℕ => β (s_seq k) := by
        ext k
        exact C.chart.left_inv ((h_lt_in _ (hs_seq_Ico k)).2 (s_seq k) ⟨(hs_seq_Ico k).1, le_rfl⟩).1
      rw [heq]; exact hβ.continuous.continuousAt.tendsto.comp hs_seq_tendsto
    have hτ_lim_pos : 0 < τ_lim := by
      refine lt_of_le_of_ne hτ_lim_nn fun hzero => ?_
      have hτ0_t : Tendsto (fun k : ℕ => y_seq k 0) atTop (nhds 0) := by
        simpa [y_seq, τ_seq, ← hzero] using hτ_tendsto
      exact C.hboundary_collar y_seq x_lim (β s_star) hy_seq_tgt hτ0_t hx_tendsto hx_lim_U
        hβ_seq_tendsto
    let y_lim : Vec4 := joinTimeSpatial4 τ_lim x_lim
    have hy_lim_tgt : y_lim ∈ C.chart.target := by
      rw [C.htarget]
      exact ⟨⟨hτ_lim_pos, lt_of_le_of_lt hτ_lim_le (h0_τ.2.trans B.hT₁_lt)⟩, hx_lim_U⟩
    have hy_seq_lim : Tendsto y_seq atTop (nhds y_lim) := by
      have heq : y_seq = fun k : ℕ => joinTimeSpatial4 (τ_seq k) (x_seq k) := by
        ext k : 1; exact (joinTimeSpatial4_spatialProj4 (y_seq k)).symm
      rw [heq]
      exact continuous_joinTimeSpatial4.continuousAt.tendsto.comp (hτ_tendsto.prodMk_nhds hx_tendsto)
    have hsymm_lim : Tendsto (fun k : ℕ => C.chart.symm (y_seq k)) atTop
        (nhds (C.chart.symm y_lim)) :=
      ((C.chart.continuousOn_symm.continuousAt (C.chart.open_target.mem_nhds hy_lim_tgt)).tendsto.comp
        hy_seq_lim)
    have hβ_eq : β s_star = C.chart.symm y_lim := tendsto_nhds_unique hβ_seq_tendsto hsymm_lim
    have hβ_star_open : β s_star ∈ B.openBox := by
      rw [hβ_eq]; refine ⟨C.chart.map_target hy_lim_tgt, ?_, ?_⟩
      · rw [C.chart.right_inv hy_lim_tgt]
        exact ⟨hτ_lim_pos, lt_of_le_of_lt hτ_lim_le h0_τ.2⟩
      · rw [C.chart.right_inv hy_lim_tgt, spatialProj4_joinTimeSpatial4, Metric.mem_ball, dist_eq_norm]
        exact hx_lim_norm
    have hs_star_in : s_star ∈ S_in := by
      refine ⟨hs_star_Icc, fun u hu => ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hβ_star_open
      · exact (h_lt_in u ⟨hu.1, hlt⟩).2 u ⟨hu.1, le_rfl⟩
    obtain ⟨η, hη_pos, hball_η⟩ := Metric.isOpen_iff.mp hU_open s_star hβ_star_open
    obtain ⟨s_b, hs_b_mem, hs_b_lt⟩ := (csInf_lt_iff hB_bdd hB_ne).mp
      (lt_add_of_pos_right s_star (half_pos hη_pos))
    refine hs_b_mem.2 ⟨hs_b_mem.1, fun u hu => ?_⟩
    by_cases hus : u ≤ s_star
    · exact hs_star_in.2 u ⟨hu.1, hus⟩
    · push Not at hus; apply hball_η
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hus)]
      linarith [hu.2, hs_b_lt]
  intro s hs
  have hs_open : β s ∈ B.openBox := h1_mem.2 s hs
  obtain ⟨hτ_le0, hx_le⟩ := h_on_prefix 1 h1_mem s hs
  have hstep_s1 := collarBox_curve_step_bounds4 B hβ hs.2
    (fun r hr => (h1_mem.2 r ⟨hs.1.trans hr.1, hr.2⟩).1)
    (fun r hr => ⟨(h1_mem.2 r ⟨hs.1.trans hr.1, hr.2⟩).2.1.1,
      (h1_mem.2 r ⟨hs.1.trans hr.1, hr.2⟩).2.1.2.le⟩)
    (fun r hr => Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [B.hR_pos])
        (h1_mem.2 r ⟨hs.1.trans hr.1, hr.2⟩).2.2))
    (fun r hr => hcausal r ⟨hs.1.trans hr.1, hr.2⟩)
  refine ⟨hs_open, hstep_s1.1, hτ_le0, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  linarith [hx_le, hr_init_lt]

/-- Smooth bump equal to `1` on `[-δ/2, 1 + δ/2]` and `0` outside `(-δ, 1 + δ)` for `δ > 0`. -/
def smoothClampBump4 (δ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((2 / δ) * t + 2) *
    (1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1))

/-- Smooth clamping map equal to `t` on `[-δ/2, 1 + δ/2]` and mapping `ℝ` into `[-δ, 1 + δ]`. -/
def smoothClampInterval4 (δ : ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + smoothClampBump4 δ t * (t - 1 / 2)

lemma contDiff_smoothClampInterval4 (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothClampInterval4 δ) := by
  unfold smoothClampInterval4 smoothClampBump4
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (2 / δ) * t + 2) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (2 / δ) * (t - 1) - 1) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  exact contDiff_const.add
    (((Real.smoothTransition.contDiff.comp h1).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp h2))).mul
      (contDiff_id.sub contDiff_const))

lemma smoothClampInterval4_eq_self {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-δ / 2) (1 + δ / 2)) :
    smoothClampInterval4 δ t = t := by
  unfold smoothClampInterval4 smoothClampBump4
  have h_left : 1 ≤ (2 / δ) * t + 2 := by
    have h1 : (2 / δ) * (-δ / 2) ≤ (2 / δ) * t :=
      mul_le_mul_of_nonneg_left ht.1 (by positivity)
    have h2 : (2 / δ) * (-δ / 2) = -1 := by have hne : δ ≠ 0 := hδ.ne'; field_simp [hne]
    linarith
  have h_right : (2 / δ) * (t - 1) - 1 ≤ 0 := by
    have h1 : (2 / δ) * (t - 1) ≤ (2 / δ) * (δ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    have h2 : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    linarith
  rw [Real.smoothTransition.one_of_one_le h_left,
    Real.smoothTransition.zero_of_nonpos h_right]
  ring

lemma smoothClampInterval4_mem_Icc {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    smoothClampInterval4 δ t ∈ Set.Icc (-δ) (1 + δ) := by
  unfold smoothClampInterval4 smoothClampBump4
  by_cases hle : t ≤ -δ
  · have h0 : (2 / δ) * t + 2 ≤ 0 := by
      have h1 : (2 / δ) * t ≤ (2 / δ) * (-δ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : (2 / δ) * (-δ) = -2 := by have hne : δ ≠ 0 := hδ.ne'; field_simp [hne]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h0]
    exact ⟨by linarith, by linarith⟩
  · by_cases hge : 1 + δ ≤ t
    · have h1 : 1 ≤ (2 / δ) * (t - 1) - 1 := by
        have hm1 : (2 / δ) * δ ≤ (2 / δ) * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hm2 : (2 / δ) * δ = 2 := by field_simp [hδ.ne']
        linarith
      rw [Real.smoothTransition.one_of_one_le h1]
      exact ⟨by linarith, by linarith⟩
    · push Not at hle hge
      let θ : ℝ := Real.smoothTransition ((2 / δ) * t + 2) *
        (1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1))
      have hθ0 : 0 ≤ θ := mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      have hθ1 : θ ≤ 1 := by
        have ha := Real.smoothTransition.le_one ((2 / δ) * t + 2)
        have hb : 1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1) ≤ 1 :=
          sub_le_self 1 (Real.smoothTransition.nonneg _)
        have hb0 : 0 ≤ 1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1) :=
          sub_nonneg.mpr (Real.smoothTransition.le_one _)
        nlinarith
      change (1 / 2 : ℝ) + θ * (t - 1 / 2) ∈ Set.Icc (-δ) (1 + δ)
      have hconv : (1 / 2 : ℝ) + θ * (t - 1 / 2) = (1 - θ) * (1 / 2) + θ * t := by ring
      rw [hconv]
      exact ⟨by nlinarith, by nlinarith⟩

/-- **Lifting a Slope-`(5 / 6)` Curve into `B.openBox` (`lift_nearlyMinkowski_curve_to_openBox4`):** -/
lemma lift_nearlyMinkowski_curve_to_openBox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {U_c : Set Vec4} (hU_open : IsOpen U_c) (hU_target : U_c ⊆ c.target)
    (hM_near : ∀ y ∈ U_c, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - minkowskiMat4 a b| ≤ 1 / 500)
    {x₀ x₁ : M} (hx₀_in : x₀ ∈ B.innerBox)
    (hx₀ : ι x₀ ∈ c.source) (hx₁ : ι x₁ ∈ c.source)
    (hT_x₀ : g_ext.form (ι x₀) (mfderiv I₄ I₄ ι x₀ (T.field x₀))
      (AtlasChart.field c (basisVec4 0) (ι x₀)) < 0)
    {α₀ : ℝ → Vec4} (hα₀_smooth : ContDiff ℝ (⊤ : ℕ∞) α₀)
    (hα₀_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, α₀ t ∈ U_c)
    (hα₀_0 : α₀ 0 = c (ι x₀)) (hα₀_1 : α₀ 1 = c (ι x₁))
    (hα₀_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (α₀ t) ∈ Set.range ι)
    (hα₀_cone : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv α₀ t) 0 ∧ ‖spatialProj4 (deriv α₀ t)‖ ≤ (5 / 6 : ℝ) * (deriv α₀ t) 0) :
    ∃ β : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
      β 0 = x₀ ∧ β 1 = x₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ι (β t) = c.symm (α₀ t) ∧
        β t ∈ B.openBox ∧
        (C.chart x₁) 0 ≤ (C.chart (β t)) 0 ∧
        (C.chart (β t)) 0 ≤ (C.chart x₀) 0 ∧
        spatialProj4 (C.chart (β t)) ∈ Metric.closedBall x_star (9 * B.R_star / 16) ∧
        g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.field (β t)))
          (AtlasChart.field c (basisVec4 0) (ι (β t))) < 0) := by
  let cp := pullbackChart4 h_ext c hc x₀
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext c hc x₀
  let U_t : Set ℝ := α₀ ⁻¹' (U_c ∩ cp.target)
  have hUt_open : IsOpen U_t :=
    (hU_open.inter cp.open_target).preimage hα₀_smooth.continuous
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U_t := fun t ht =>
    ⟨hα₀_U t ht, hU_target (hα₀_U t ht), hα₀_range t ht⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := isCompact_Icc.exists_thickening_subset_open hUt_open hIcc_sub
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hIcc_δ : Set.Icc (-δ) (1 + δ) ⊆ U_t := by
    intro τ hτ; apply hε_sub; rw [Metric.mem_thickening_iff]
    by_cases h0 : τ < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [δ] at hτ; linarith [hτ.1]
    · by_cases h1 : 1 < τ
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp [δ] at hτ; linarith [hτ.2]
      · refine ⟨τ, ⟨by linarith, by linarith⟩, ?_⟩; simpa using hε_pos
  let α : ℝ → Vec4 := fun τ => α₀ (smoothClampInterval4 δ τ)
  have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α :=
    hα₀_smooth.comp (contDiff_smoothClampInterval4 δ)
  have hα_mem_U : ∀ τ : ℝ, α τ ∈ U_c ∩ cp.target := fun τ =>
    hIcc_δ (smoothClampInterval4_mem_Icc hδ_pos τ)
  have hα_cp : ∀ τ : ℝ, α τ ∈ cp.target := fun τ => (hα_mem_U τ).2
  have hα_c : ∀ τ : ℝ, α τ ∈ c.target := fun τ => hU_target (hα_mem_U τ).1
  let β : ℝ → M := fun τ => cp.symm (α τ)
  obtain ⟨hβ_smooth, hβ_vel⟩ := contMDiff_and_velocity_of_chartCurve4 cp hcp hα_smooth hα_cp
  change ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β at hβ_smooth
  have hα_eq_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t = α₀ t ∧ deriv α t = deriv α₀ t := by
    intro t ht
    have ht_in : t ∈ Set.Icc (-δ / 2) (1 + δ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hval : α t = α₀ t := by dsimp [α]; rw [smoothClampInterval4_eq_self hδ_pos ht_in]
    have hev : α =ᶠ[𝓝 t] α₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t ∈ Set.Ioo (-δ / 2) (1 + δ / 2))] with τ hτ
      dsimp [α]; rw [smoothClampInterval4_eq_self hδ_pos ⟨hτ.1.le, hτ.2.le⟩]
    exact ⟨hval, hev.deriv_eq⟩
  have hβ_ι : ∀ τ : ℝ, ι (β τ) = c.symm (α τ) := fun τ =>
    pullbackChart4_symm_ι h_ext c hc x₀ (hα_cp τ)
  have hβ0 : β 0 = x₀ := by
    apply h_ext.injective
    rw [hβ_ι 0, (hα_eq_on 0 ⟨le_rfl, zero_le_one⟩).1, hα₀_0, c.left_inv hx₀]
  have hβ1 : β 1 = x₁ := by
    apply h_ext.injective
    rw [hβ_ι 1, (hα_eq_on 1 ⟨zero_le_one, le_rfl⟩).1, hα₀_1, c.left_inv hx₁]
  let φ : ℝ → ℝ := fun t =>
    g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.field (β t)))
      (AtlasChart.field c (basisVec4 0) (ι (β t)))
  have hφ_cont : Continuous φ := by
    have hβ_cp_src : ∀ t : ℝ, β t ∈ cp.source := fun t => cp.map_target (hα_cp t)
    let v_T : ℝ → Vec4 := fun t => mvfderiv I₄ cp (β t) (T.field (β t))
    have hvT_cont : Continuous v_T := by
      rw [continuous_iff_continuousAt]
      intro t
      let secT : ℝ → TangentBundle I₄ M := fun τ => TotalSpace.mk' Vec4 (β τ) (T.field (β τ))
      have hsec_cont : Continuous secT := T.continuous.comp hβ_smooth.continuous
      have htm_cont : ContinuousAt (tangentMap I₄ I₄ cp) (secT t) :=
        ((contMDiffAt_of_mem_maximalAtlas hcp (hβ_cp_src t)).contMDiffAt_tangentMap
          (m := 0) (by simp)).continuousAt
      have hsnd_cont : Continuous (fun z : TangentBundle I₄ Vec4 => z.2) :=
        (contMDiff_snd_tangentBundle_modelSpace (n := 1) Vec4 I₄).continuous
      have hvT_eq : v_T = fun τ => (tangentMap I₄ I₄ cp (secT τ)).2 := by ext τ; rfl
      rw [hvT_eq]
      exact hsnd_cont.continuousAt.comp (htm_cont.comp hsec_cont.continuousAt)
    have hφ_eq : φ = fun t =>
        ∑ a : Fin 4, cMetricInChart4 g_ext c (α t) a 0 * v_T t a := by
      ext t
      have hT_frame : T.field (β t) = AtlasChart.field cp (v_T t) (β t) :=
        (AtlasConnection.frame_velocity cp hcp (β t) (hβ_cp_src t) (T.field (β t))).symm
      have hpush_T : mfderiv I₄ I₄ ι (β t) (T.field (β t)) =
          AtlasChart.field c (v_T t) (c.symm (α t)) := by
        rw [hT_frame, mfderiv_ι_field_pullbackChart4 h_ext c hc x₀ (hβ_cp_src t) (v_T t),
          hβ_ι t]
      dsimp [φ]; rw [hpush_T]
      conv_lhs => rw [hβ_ι t]
      rw [cMetricInChart4_form_field4 g_ext c (hα_c t) (v_T t) (basisVec4 0)]
      refine Finset.sum_congr rfl fun a _ => by simp [basisVec4_apply]
    rw [hφ_eq]
    refine continuous_finsetSum Finset.univ fun a _ => ?_
    have hM_a0 : Continuous (fun t : ℝ => cMetricInChart4 g_ext c (α t) a 0) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact ((cMetricInChart4_continuousOn g_ext c hc a 0).continuousAt
        (c.open_target.mem_nhds (hα_c t))).comp hα_smooth.continuous.continuousAt
    exact hM_a0.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp hvT_cont)
  have hφ0 : φ 0 < 0 := by dsimp [φ]; rwa [hβ0]
  have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := by
    intro t _ hzero
    have hT_time : g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.field (β t)))
        (mfderiv I₄ I₄ ι (β t) (T.field (β t))) < 0 := by
      rw [h_ext.isometry]; exact T.timelike (β t)
    have he0_time : g_ext.form (ι (β t)) (AtlasChart.field c (basisVec4 0) (ι (β t)))
        (AtlasChart.field c (basisVec4 0) (ι (β t))) < 0 := by
      rw [hβ_ι t, cMetricInChart4_form_field4 g_ext c (hα_c t) (basisVec4 0) (basisVec4 0)]
      have hM00 : cMetricInChart4 g_ext c (α t) 0 0 < 0 := by
        have h0 := (abs_le.mp (hM_near (α t) (hα_mem_U t).1 0 0)).2
        have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
        linarith
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have he0_ne : AtlasChart.field c (basisVec4 0) (ι (β t)) ≠ 0 := fun hz => by
      simp [hz] at he0_time
    linarith [continuousMetric_positive_perpendicular g_ext hT_time he0_ne hzero]
  have hφ_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t < 0 := by
    intro t ht
    by_contra hnot_neg; push Not at hnot_neg
    have hpos : 0 < φ t := lt_of_le_of_ne hnot_neg (hφ_ne t ht).symm
    have hmem0 : (0 : ℝ) ∈ φ '' Set.Icc (0 : ℝ) t :=
      isPreconnected_Icc.intermediate_value ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        (hφ_cont.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hφ0.le, hpos.le⟩
    rcases hmem0 with ⟨τ, hτ, hφτ⟩
    exact hφ_ne τ ⟨hτ.1, hτ.2.trans ht.2⟩ hφτ
  have hβ_causal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g.form (β t) (curveVelocity (I := I₄) β t) (curveVelocity (I := I₄) β t) < 0 ∧
      g.form (β t) (T.field (β t)) (curveVelocity (I := I₄) β t) < 0 := by
    intro t ht
    have hβ_cp_src : β t ∈ cp.source := cp.map_target (hα_cp t)
    have hpush_vel : mfderiv I₄ I₄ ι (β t) (curveVelocity (I := I₄) β t) =
        AtlasChart.field c (deriv α₀ t) (ι (β t)) := by
      rw [hβ_vel t, mfderiv_ι_field_pullbackChart4 h_ext c hc x₀ hβ_cp_src (deriv α t),
        (hα_eq_on t ht).2]
    obtain ⟨hcone0, hcone_sp⟩ := hα₀_cone t ht
    obtain ⟨hM_quad, hM_pair⟩ := nearlyMinkowski_timelike_of_slope_le_five_sixths
      (cMetricInChart4 g_ext c (α₀ t)) (hM_near (α₀ t) (hα₀_U t ht)) hcone0 hcone_sp
    have hy_c : α₀ t ∈ c.target := hU_target (hα₀_U t ht)
    have hsymm_eq : c.symm (α₀ t) = ι (β t) := by rw [hβ_ι t, (hα_eq_on t ht).1]
    have hvel_time : g_ext.form (ι (β t)) (AtlasChart.field c (deriv α₀ t) (ι (β t)))
        (AtlasChart.field c (deriv α₀ t) (ι (β t))) < 0 := by
      rw [← hsymm_eq, cMetricInChart4_form_field4 g_ext c hy_c]; exact hM_quad
    have he0_vel : g_ext.form (ι (β t)) (AtlasChart.field c (basisVec4 0) (ι (β t)))
        (AtlasChart.field c (deriv α₀ t) (ι (β t))) < 0 := by
      rw [← hsymm_eq, cMetricInChart4_form_field4 g_ext c hy_c]
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM_pair
    have he0_time : g_ext.form (ι (β t)) (AtlasChart.field c (basisVec4 0) (ι (β t)))
        (AtlasChart.field c (basisVec4 0) (ι (β t))) < 0 := by
      rw [← hsymm_eq, cMetricInChart4_form_field4 g_ext c hy_c]
      have hM00 : cMetricInChart4 g_ext c (α₀ t) 0 0 < 0 := by
        have h0 := (abs_le.mp (hM_near (α₀ t) (hα₀_U t ht) 0 0)).2
        have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
        linarith
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have hT_time : g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.field (β t)))
        (mfderiv I₄ I₄ ι (β t) (T.field (β t))) < 0 := by
      rw [h_ext.isometry]; exact T.timelike (β t)
    refine ⟨by rw [← h_ext.isometry, hpush_vel]; exact hvel_time, ?_⟩
    rw [← h_ext.isometry, hpush_vel]
    exact continuousMetric_timelike_same_cone g_ext hT_time he0_time hvel_time
      (hφ_neg t ht) he0_vel
  have hconf := collarBox_future_curve_confined4 B hβ_smooth
    (r₀ := B.R_star / 2) (by linarith [B.hR_pos]) (by linarith [B.hR_pos])
    (by rw [hβ0]; exact hx₀_in.1) (by rw [hβ0]; exact hx₀_in.2.1) (by rw [hβ0]; exact hx₀_in.2.2) hβ_causal
  refine ⟨β, hβ_smooth, hβ0, hβ1, fun t ht => ?_⟩
  obtain ⟨ht_box, ht_lo, ht_hi, ht_ball⟩ := hconf t ht
  rw [hβ0] at ht_hi; rw [hβ1] at ht_lo
  have hcb : spatialProj4 (C.chart (β t)) ∈ Metric.closedBall x_star (9 * B.R_star / 16) := by
    have h9 : B.R_star / 2 + B.R_star / 16 = 9 * B.R_star / 16 := by ring
    rw [← h9]; exact Metric.ball_subset_closedBall ht_ball
  exact ⟨by rw [hβ_ι t, (hα_eq_on t ht).1], ht_box, ht_lo, ht_hi, hcb, hφ_neg t ht⟩

/-- **Localized Homotopy No-Exit Principle (`homotopy_stays_in_openBox4`):** -/
theorem homotopy_stays_in_openBox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {U_c : Set Vec4} (hU_open : IsOpen U_c) (hU_target : U_c ⊆ c.target)
    (hM_near : ∀ y ∈ U_c, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - minkowskiMat4 a b| ≤ 1 / 500)
    {x₀ x₁ : M} (hx₀_in : x₀ ∈ B.innerBox)
    (hx₀ : ι x₀ ∈ c.source) (hx₁ : ι x₁ ∈ c.source)
    (hT_x₀ : g_ext.form (ι x₀) (mfderiv I₄ I₄ ι x₀ (T.field x₀))
      (AtlasChart.field c (basisVec4 0) (ι x₀)) < 0)
    {H : ℝ → ℝ → Vec4}
    (hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hH_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H s t ∈ U_c)
    (hH_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 0 = c (ι x₀))
    (hH_one : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 1 = c (ι x₁))
    (hH_base : ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (H 0 t) ∈ Set.range ι)
    (hH_cone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv (H s) t) 0 ∧
        ‖spatialProj4 (deriv (H s) t)‖ ≤ (5 / 6 : ℝ) * (deriv (H s) t) 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (H s t) ∈ ι '' B.openBox := by
  have hH_cont : Continuous (Function.uncurry H) := hH_smooth.continuous
  have hH_s_smooth : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (H s) := fun s =>
    hH_smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨β_init, _, _, hβ_init1, hβ_init_props⟩ :=
    lift_nearlyMinkowski_curve_to_openBox4 B h_ext hc hU_open hU_target hM_near hx₀_in hx₀ hx₁ hT_x₀
      (hH_s_smooth 0) (hH_U 0 ⟨le_rfl, zero_le_one⟩) (hH_zero 0 ⟨le_rfl, zero_le_one⟩)
      (hH_one 0 ⟨le_rfl, zero_le_one⟩) hH_base (hH_cone 0 ⟨le_rfl, zero_le_one⟩)
  have hx₁_box : x₁ ∈ B.openBox := by
    rw [← hβ_init1]; exact (hβ_init_props 1 ⟨zero_le_one, le_rfl⟩).2.1
  let τ_lo : ℝ := (C.chart x₁) 0
  let τ_hi : ℝ := (C.chart x₀) 0
  have hτ_lo_pos : 0 < τ_lo := hx₁_box.2.1.1
  have hτ_hi_lt : τ_hi < B.T₁ := hx₀_in.2.1.2
  let K_coord : Set Vec4 :=
    (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) ''
      (Set.Icc τ_lo τ_hi ×ˢ Metric.closedBall x_star (9 * B.R_star / 16))
  have hK_coord_comp : IsCompact K_coord :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image continuous_joinTimeSpatial4
  have hK_coord_tgt : K_coord ⊆ C.chart.target := by
    rintro _ ⟨⟨τ, x⟩, ⟨hτ, hx⟩, rfl⟩
    rw [C.htarget]
    refine ⟨⟨lt_of_lt_of_le hτ_lo_pos hτ.1, lt_of_le_of_lt hτ.2 (hτ_hi_lt.trans B.hT₁_lt)⟩, ?_⟩
    exact B.hball_U (Metric.closedBall_subset_closedBall (by linarith [B.hR_pos]) hx)
  let K_box : Set M := C.chart.symm '' K_coord
  have hK_box_comp : IsCompact K_box :=
    hK_coord_comp.image_of_continuousOn (C.chart.continuousOn_symm.mono hK_coord_tgt)
  have hK_box_sub : K_box ⊆ B.openBox := by
    rintro _ ⟨y, ⟨⟨τ, x⟩, ⟨hτ, hx⟩, rfl⟩, rfl⟩
    have hy_tgt : joinTimeSpatial4 τ x ∈ C.chart.target :=
      hK_coord_tgt ⟨⟨τ, x⟩, ⟨hτ, hx⟩, rfl⟩
    refine ⟨C.chart.map_target hy_tgt, ?_, ?_⟩
    · rw [C.chart.right_inv hy_tgt]
      exact ⟨lt_of_lt_of_le hτ_lo_pos hτ.1, lt_of_le_of_lt hτ.2 hτ_hi_lt⟩
    · rw [C.chart.right_inv hy_tgt, spatialProj4_joinTimeSpatial4]
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]
      linarith [B.hR_pos, hx]
  have hK_img_closed : IsClosed (ι '' K_box) :=
    (hK_box_comp.image h_ext.smooth_emb.continuous).isClosed
  let S_good : Set ℝ :=
    {s ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (H s t) ∈ Set.range ι}
  have h_lift_mem_K : ∀ s ∈ S_good, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c.symm (H s t) ∈ ι '' K_box := by
    intro s hs t ht
    obtain ⟨β, _, _, _, hβ_p⟩ :=
      lift_nearlyMinkowski_curve_to_openBox4 B h_ext hc hU_open hU_target hM_near hx₀_in hx₀ hx₁ hT_x₀
        (hH_s_smooth s) (hH_U s hs.1) (hH_zero s hs.1) (hH_one s hs.1) hs.2 (hH_cone s hs.1)
    obtain ⟨hι_eq, hbox_t, hlo_t, hhi_t, hcb_t, _⟩ := hβ_p t ht
    rw [← hι_eq]
    refine Set.mem_image_of_mem ι ⟨C.chart (β t), ?_, C.chart.left_inv hbox_t.1⟩
    exact ⟨((C.chart (β t)) 0, spatialProj4 (C.chart (β t))), ⟨⟨hlo_t, hhi_t⟩, hcb_t⟩,
      joinTimeSpatial4_spatialProj4 (C.chart (β t))⟩
  have hS_closed : IsClosed S_good := by
    have hS_alt : S_good =
        ⋂ t ∈ Set.Icc (0 : ℝ) 1,
          {s ∈ Set.Icc (0 : ℝ) 1 | c.symm (H s t) ∈ ι '' K_box} := by
      ext s; simp only [S_good, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hs t ht; exact ⟨hs.1, h_lift_mem_K s hs t ht⟩
      · intro hs
        refine ⟨(hs 0 ⟨le_rfl, zero_le_one⟩).1, fun t ht => ?_⟩
        rcases (hs t ht).2 with ⟨q, _, hq⟩; exact ⟨q, hq⟩
    rw [hS_alt]
    refine isClosed_biInter fun t ht => ?_
    have hmap_cont : ContinuousOn (fun s : ℝ => c.symm (H s t)) (Set.Icc (0 : ℝ) 1) := by
      have hHs : ContinuousOn (fun s : ℝ => H s t) (Set.Icc (0 : ℝ) 1) :=
        (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact c.continuousOn_symm.comp hHs fun s hs => hU_target (hH_U s hs t ht)
    exact hmap_cont.preimage_isClosed_of_isClosed isClosed_Icc hK_img_closed
  let cp := pullbackChart4 h_ext c hc x₀
  have hS_open_rel : ∀ s₀ ∈ S_good, ∃ U_s : Set ℝ, IsOpen U_s ∧ s₀ ∈ U_s ∧
      U_s ∩ Set.Icc (0 : ℝ) 1 ⊆ S_good := by
    intro s₀ hs₀
    let W : Set (ℝ × ℝ) := (Function.uncurry H) ⁻¹' cp.target
    have hW_open : IsOpen W := cp.open_target.preimage hH_cont
    have h_sub_W : ({s₀} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ W := by
      rintro ⟨s, t⟩ ⟨hs_eq, ht⟩
      dsimp at hs_eq ht; rw [Set.mem_singleton_iff] at hs_eq; rw [hs_eq]
      exact ⟨hU_target (hH_U s₀ hs₀.1 t ht), hs₀.2 t ht⟩
    obtain ⟨U_s, _, hUs_open, _, hs₀_Us, hIcc_Ut, hprod_sub⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := s₀)) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hW_open h_sub_W
    refine ⟨U_s, hUs_open, hs₀_Us (Set.mem_singleton s₀), fun s ⟨hsU, hsIcc⟩ => ⟨hsIcc, fun t ht => ?_⟩⟩
    exact (hprod_sub (Set.mk_mem_prod hsU (hIcc_Ut ht))).2
  have h0_good : (0 : ℝ) ∈ S_good := ⟨⟨le_rfl, zero_le_one⟩, hH_base⟩
  have hall_good : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∈ S_good := by
    intro s₁ hs₁_Icc
    by_contra hs₁_not
    let B_bad : Set ℝ := Set.Icc (0 : ℝ) 1 \ S_good
    have hB_ne : B_bad.Nonempty := ⟨s₁, hs₁_Icc, hs₁_not⟩
    have hB_bdd : BddBelow B_bad := ⟨0, fun s hs => hs.1.1⟩
    let s_star : ℝ := sInf B_bad
    have hs_star_Icc : s_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csInf hB_ne fun s hs => hs.1.1, (csInf_le hB_bdd ⟨hs₁_Icc, hs₁_not⟩).trans hs₁_Icc.2⟩
    have h_below : ∀ s ∈ Set.Ico (0 : ℝ) s_star, s ∈ S_good := by
      intro s ⟨hs0, hss⟩; by_contra hs_not
      exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨hs0, hss.le.trans hs_star_Icc.2⟩, hs_not⟩) hss
    have hs_star_good : s_star ∈ S_good := by
      by_cases h0_eq : s_star = 0
      · rwa [h0_eq]
      · have h0_lt : 0 < s_star := lt_of_le_of_ne hs_star_Icc.1 (Ne.symm h0_eq)
        rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let s_try : ℝ := max 0 (s_star - ε / 2)
        have hs_try : s_try ∈ Set.Ico (0 : ℝ) s_star :=
          ⟨le_max_left _ _, max_lt h0_lt (by linarith)⟩
        refine ⟨s_try, h_below s_try hs_try, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_try.2)]
        have : s_star - ε / 2 ≤ s_try := le_max_right _ _
        linarith
    obtain ⟨U_s, hUs_open, hs_Us, hUs_sub⟩ := hS_open_rel s_star hs_star_good
    obtain ⟨η, hη_pos, hball_Us⟩ := Metric.isOpen_iff.mp hUs_open s_star hs_Us
    obtain ⟨s_bad, hs_bad_mem, hs_bad_lt⟩ := (csInf_lt_iff hB_bdd hB_ne).mp
      (lt_add_of_pos_right s_star hη_pos)
    have hs_bad_ge : s_star ≤ s_bad := csInf_le hB_bdd hs_bad_mem
    have hs_bad_ball : s_bad ∈ Metric.ball s_star η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_bad_ge)]
      linarith
    exact hs_bad_mem.2 (hUs_sub ⟨hball_Us hs_bad_ball, hs_bad_mem.1⟩)
  intro s hs t ht
  exact Set.image_mono hK_box_sub (h_lift_mem_K s (hall_good s hs) t ht)

lemma convex_cylSet4 (ε₀ R₁ : ℝ) : Convex ℝ (cylSet4 ε₀ R₁) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hxsp⟩
  rcases hy with ⟨hy0, hysp⟩
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ε₀ + b * ε₀ := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab, one_mul, one_mul]; exact hy0
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx0 ha_pos)
              (mul_le_mul_of_nonneg_left hy0.le hb)
      _ = ε₀ := by rw [← add_mul, hab, one_mul]
  · rw [spatialProj4_linear]
    calc ‖a • spatialProj4 x + b • spatialProj4 y‖
        ≤ ‖a • spatialProj4 x‖ + ‖b • spatialProj4 y‖ := norm_add_le _ _
      _ = a * ‖spatialProj4 x‖ + b * ‖spatialProj4 y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * R₁ + b * R₁ := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab, one_mul, one_mul]; exact hysp
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxsp ha_pos)
              (mul_le_mul_of_nonneg_left hysp.le hb)
      _ = R₁ := by rw [← add_mul, hab, one_mul]

/-- Linear homotopy between two smooth slope-`5/6` curves `β₀, α₁ : ℝ → Vec4` in `cylSet4 ε₀ R₁`
with matching endpoints `c (ι x₀)` (`x₀ ∈ B.innerBox`) and `c (ι x₁)`. -/
lemma linear_cone_homotopy_mem_openBox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {c : OpenPartialHomeomorph M_ext Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {ε₀ R₁ : ℝ} (hcyl_target : cylSet4 ε₀ R₁ ⊆ c.target)
    (hM_near : ∀ y ∈ cylSet4 ε₀ R₁, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - minkowskiMat4 a b| ≤ 1 / 500)
    {x₀ x₁ : M} (hx₀_in : x₀ ∈ B.innerBox)
    (hx₀ : ι x₀ ∈ c.source) (hx₁ : ι x₁ ∈ c.source)
    (hT_x₀ : g_ext.form (ι x₀) (mfderiv I₄ I₄ ι x₀ (T.field x₀))
      (AtlasChart.field c (basisVec4 0) (ι x₀)) < 0)
    {β₀ α₁ : ℝ → Vec4}
    (hβ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) β₀) (hα₁_smooth : ContDiff ℝ (⊤ : ℕ∞) α₁)
    (hβ₀_0 : β₀ 0 = c (ι x₀)) (hβ₀_1 : β₀ 1 = c (ι x₁))
    (hα₁_0 : α₁ 0 = c (ι x₀)) (hα₁_1 : α₁ 1 = c (ι x₁))
    (hβ₀_cyl : ∀ u ∈ Set.Icc (0 : ℝ) 1, β₀ u ∈ cylSet4 ε₀ R₁)
    (hα₁_cyl : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ cylSet4 ε₀ R₁)
    (hβ₀_range : ∀ u ∈ Set.Icc (0 : ℝ) 1, c.symm (β₀ u) ∈ Set.range ι)
    (hβ₀_cone : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv β₀ u) 0 ∧ ‖spatialProj4 (deriv β₀ u)‖ ≤ (5 / 6 : ℝ) * (deriv β₀ u) 0)
    (hα₁_cone : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv α₁ u) 0 ∧ ‖spatialProj4 (deriv α₁ u)‖ ≤ (5 / 6 : ℝ) * (deriv α₁ u) 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, c.symm (α₁ u) ∈ ι '' B.openBox := by
  let H : ℝ → ℝ → Vec4 := fun s u => (1 - s) • β₀ u + s • α₁ u
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) :=
    ((contDiff_const.sub contDiff_fst).smul (hβ₀_smooth.comp contDiff_snd)).add
      (contDiff_fst.smul (hα₁_smooth.comp contDiff_snd))
  have hH_deriv : ∀ s u : ℝ, deriv (H s) u = (1 - s) • deriv β₀ u + s • deriv α₁ u := by
    intro s u
    have hd0 : HasDerivAt β₀ (deriv β₀ u) u :=
      (hβ₀_smooth.differentiable (by simp) u).hasDerivAt
    have hd1 : HasDerivAt α₁ (deriv α₁ u) u :=
      (hα₁_smooth.differentiable (by simp) u).hasDerivAt
    exact ((hd0.const_smul (1 - s)).add (hd1.const_smul s)).deriv
  have hH_all := homotopy_stays_in_openBox4 B h_ext hc (isOpen_cylSet4 ε₀ R₁) hcyl_target hM_near
    hx₀_in hx₀ hx₁ hT_x₀ hH_smooth
    (fun s hs u hu => convex_cylSet4 ε₀ R₁ (hβ₀_cyl u hu) (hα₁_cyl u hu)
      (by linarith [hs.2]) hs.1 (by ring))
    (fun s _ => by dsimp [H]; rw [hβ₀_0, hα₁_0]; ext a; simp; ring)
    (fun s _ => by dsimp [H]; rw [hβ₀_1, hα₁_1]; ext a; simp; ring)
    (fun u hu => by
      have : H 0 u = β₀ u := by dsimp [H]; simp
      rw [this]; exact hβ₀_range u hu)
    (fun s hs u hu => by
      rw [hH_deriv s u]
      obtain ⟨hc0_0, hc0_sp⟩ := hβ₀_cone u hu
      obtain ⟨hc1_0, hc1_sp⟩ := hα₁_cone u hu
      refine ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · linarith
        · have h1 : 0 ≤ (1 - s) * (deriv β₀ u) 0 := mul_nonneg (by linarith [hs.2]) hc0_0.le
          have h2 : 0 < s * (deriv α₁ u) 0 := mul_pos hs_pos hc1_0
          linarith
      · rw [spatialProj4_linear]
        have hn0 : ‖(1 - s) • spatialProj4 (deriv β₀ u)‖ =
            (1 - s) * ‖spatialProj4 (deriv β₀ u)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
        have hn1 : ‖s • spatialProj4 (deriv α₁ u)‖ =
            s * ‖spatialProj4 (deriv α₁ u)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        calc ‖(1 - s) • spatialProj4 (deriv β₀ u) + s • spatialProj4 (deriv α₁ u)‖
            ≤ ‖(1 - s) • spatialProj4 (deriv β₀ u)‖ + ‖s • spatialProj4 (deriv α₁ u)‖ :=
              norm_add_le _ _
          _ = (1 - s) * ‖spatialProj4 (deriv β₀ u)‖ + s * ‖spatialProj4 (deriv α₁ u)‖ := by
              rw [hn0, hn1]
          _ ≤ (1 - s) * ((5 / 6 : ℝ) * (deriv β₀ u) 0) + s * ((5 / 6 : ℝ) * (deriv α₁ u) 0) :=
              add_le_add (mul_le_mul_of_nonneg_left hc0_sp (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hc1_sp hs.1)
          _ = (5 / 6 : ℝ) * (((1 - s) • deriv β₀ u + s • deriv α₁ u) 0) := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  intro u hu
  have h1 := hH_all 1 ⟨zero_le_one, le_rfl⟩ u hu
  have heq : H 1 u = α₁ u := by dsimp [H]; simp
  rwa [heq] at h1


/-! ### 4. Smoothed Three-Point Cone Curves and `(7 / 4)`-Lipschitz First-Exit Boundary Graphs -/

def smoothRamp4 (δ : ℝ) (s : ℝ) : ℝ :=
  (s + √(s ^ 2 + δ ^ 2) - δ) / 2

lemma smoothRamp4_zero {δ : ℝ} (hδ : 0 < δ) : smoothRamp4 δ 0 = 0 := by
  unfold smoothRamp4; simp [Real.sqrt_sq hδ.le]

lemma contDiff_smoothRamp4 {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothRamp4 δ) := by
  unfold smoothRamp4
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => √(s ^ 2 + δ ^ 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have hpos : s ^ 2 + δ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hδ))
    exact (((contDiff_id.pow 2).add contDiff_const).contDiffAt).sqrt hpos
  exact ((contDiff_id.add hrad).sub contDiff_const).div_const 2

lemma hasDerivAt_smoothRamp4 {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (smoothRamp4 δ) ((1 + s / √(s ^ 2 + δ ^ 2)) / 2) s := by
  unfold smoothRamp4
  have hpos : s ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + δ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (δ ^ 2)
  have hsqrt : HasDerivAt (fun x : ℝ => √(x ^ 2 + δ ^ 2))
      ((2 * s) / (2 * √(s ^ 2 + δ ^ 2))) s := hsq.sqrt hpos
  have hsimp : (2 * s) / (2 * √(s ^ 2 + δ ^ 2)) = s / √(s ^ 2 + δ ^ 2) := by
    have hrt_pos : 0 < √(s ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hrt_pos.ne']
  rw [hsimp] at hsqrt
  exact (((hasDerivAt_id s).add hsqrt).sub_const δ).div_const 2

lemma deriv_smoothRamp4_mem_Icc {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (smoothRamp4 δ) s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_smoothRamp4 hδ s).deriv]
  have hrt_pos : 0 < √(s ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs_le : |s| ≤ √(s ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
  have h1 : -√(s ^ 2 + δ ^ 2) ≤ s ∧ s ≤ √(s ^ 2 + δ ^ 2) := abs_le.mp habs_le
  have hdiv_ge : -1 ≤ s / √(s ^ 2 + δ ^ 2) := (le_div_iff₀ hrt_pos).mpr (by linarith [h1.1])
  have hdiv_le : s / √(s ^ 2 + δ ^ 2) ≤ 1 := (div_le_iff₀ hrt_pos).mpr (by linarith [h1.2])
  exact ⟨by linarith, by linarith⟩

lemma abs_smoothRamp4_nonpos {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ 0) :
    |smoothRamp4 δ s| ≤ δ / 2 := by
  unfold smoothRamp4
  have hlow : -s ≤ √(s ^ 2 + δ ^ 2) := by
    have : (-s) ^ 2 ≤ s ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg δ]
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -s)]
    exact Real.sqrt_le_sqrt this
  have hhigh : √(s ^ 2 + δ ^ 2) ≤ δ - s := by
    have : s ^ 2 + δ ^ 2 ≤ (δ - s) ^ 2 := by nlinarith
    calc √(s ^ 2 + δ ^ 2) ≤ √((δ - s) ^ 2) := Real.sqrt_le_sqrt this
      _ = δ - s := Real.sqrt_sq (by linarith)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma abs_smoothRamp4_sub_nonneg {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    |smoothRamp4 δ s - s| ≤ δ / 2 := by
  unfold smoothRamp4
  have hlow : s ≤ √(s ^ 2 + δ ^ 2) := by
    calc s = √(s ^ 2) := (Real.sqrt_sq hs).symm
      _ ≤ √(s ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have hhigh : √(s ^ 2 + δ ^ 2) ≤ s + δ := by
    have : s ^ 2 + δ ^ 2 ≤ (s + δ) ^ 2 := by nlinarith
    calc √(s ^ 2 + δ ^ 2) ≤ √((s + δ) ^ 2) := Real.sqrt_le_sqrt this
      _ = s + δ := Real.sqrt_sq (by linarith)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma exists_bound_deriv_smoothTransition4 :
    ∃ M_st : ℝ, 1 ≤ M_st ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M_st := by
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hd_cont.continuousOn
  refine ⟨max 1 M₀, le_max_left 1 M₀, fun x => ?_⟩
  by_cases hx0 : x < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx0] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    linarith [le_max_left 1 M₀]
  · by_cases hx1 : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      linarith [le_max_left 1 M₀]
    · push Not at hx0 hx1
      have hbd := hM₀ x ⟨hx0, hx1⟩
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans (le_max_right 1 M₀)

def brokenSpatialLine4 (t₀ t₁ t₂ : ℝ) (y'₀ y'₁ y'₂ : Vec3) (t : ℝ) : Vec3 :=
  if t ≤ t₁ then
    y'₁ + ((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀)
  else
    y'₁ + ((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁)

lemma norm_brokenSpatialLine4_le
    {t₀ t₁ t₂ : ℝ} {y'₀ y'₁ y'₂ : Vec3} {B : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    (hy₀ : ‖y'₀‖ ≤ B) (hy₁ : ‖y'₁‖ ≤ B) (hy₂ : ‖y'₂‖ ≤ B)
    {t : ℝ} (ht_lo : t₀ ≤ t) (ht_hi : t ≤ t₂) :
    ‖brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ ≤ 3 * B := by
  dsimp [brokenSpatialLine4]
  split_ifs with hle
  · have hΔ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
    have habs : |(t - t₁) / (t₁ - t₀)| ≤ 1 := by
      rw [abs_le]; exact ⟨(le_div_iff₀ hΔ).mpr (by linarith), (div_le_iff₀ hΔ).mpr (by linarith)⟩
    have hdiff : ‖y'₁ - y'₀‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add hy₁ hy₀)
    have hsmul : ‖((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀)‖ ≤ 1 * (B + B) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul habs hdiff (norm_nonneg _) zero_le_one
    linarith [(norm_add_le y'₁ (((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀))).trans (add_le_add hy₁ hsmul)]
  · push Not at hle
    have hΔ : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
    have habs : |(t - t₁) / (t₂ - t₁)| ≤ 1 := by
      rw [abs_le]; exact ⟨(le_div_iff₀ hΔ).mpr (by linarith), (div_le_iff₀ hΔ).mpr (by linarith)⟩
    have hdiff : ‖y'₂ - y'₁‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add hy₂ hy₁)
    have hsmul : ‖((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁)‖ ≤ 1 * (B + B) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul habs hdiff (norm_nonneg _) zero_le_one
    linarith [(norm_add_le y'₁ (((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁))).trans (add_le_add hy₁ hsmul)]

lemma exists_threePoint_spatial_curve4
    {t₀ t₁ t₂ ε_tol : ℝ} {y'₀ y'₁ y'₂ : Vec3}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (hε_tol : 0 < ε_tol)
    (hsl₁ : ‖y'₁ - y'₀‖ ≤ (5 / 8 : ℝ) * (t₁ - t₀))
    (hsl₂ : ‖y'₂ - y'₁‖ ≤ (5 / 8 : ℝ) * (t₂ - t₁)) :
    ∃ σ : ℝ → Vec3,
      ContDiff ℝ (⊤ : ℕ∞) σ ∧
      σ t₀ = y'₀ ∧ σ t₁ = y'₁ ∧ σ t₂ = y'₂ ∧
      (∀ t : ℝ, ‖deriv σ t‖ ≤ 3 / 4) ∧
      (∀ t : ℝ, ‖σ t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ < ε_tol) := by
  obtain ⟨M_st, hM_ge1, hM_st⟩ := exists_bound_deriv_smoothTransition4
  have hΔ₁ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have hΔ₂ : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  let w₁ : Vec3 := (t₁ - t₀)⁻¹ • (y'₁ - y'₀)
  let w₂ : Vec3 := (t₂ - t₁)⁻¹ • (y'₂ - y'₁)
  have hw₁_norm : ‖w₁‖ ≤ 5 / 8 := by
    dsimp [w₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ₁), inv_mul_le_iff₀ hΔ₁]
    linarith
  have hw₂_norm : ‖w₂‖ ≤ 5 / 8 := by
    dsimp [w₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ₂), inv_mul_le_iff₀ hΔ₂]
    linarith
  have hw_diff : ‖w₂ - w₁‖ ≤ 2 := by
    calc ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le _ _
      _ ≤ 5 / 8 + 5 / 8 := add_le_add hw₂_norm hw₁_norm
      _ ≤ 2 := by norm_num
  let δ : ℝ := min (ε_tol / 3)
    (min ((t₁ - t₀) / (32 * M_st)) ((t₂ - t₁) / (32 * M_st)))
  have hM_pos : 0 < 32 * M_st := by linarith
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (div_pos hΔ₁ hM_pos) (div_pos hΔ₂ hM_pos))
  have hδ_tol : 2 * δ < ε_tol := by have : δ ≤ ε_tol / 3 := min_le_left _ _; linarith
  have hδ_d1 : (2 * M_st / (t₁ - t₀)) * δ ≤ 1 / 16 := by
    have hle : δ ≤ (t₁ - t₀) / (32 * M_st) := (min_le_right _ _).trans (min_le_left _ _)
    calc (2 * M_st / (t₁ - t₀)) * δ
        ≤ (2 * M_st / (t₁ - t₀)) * ((t₁ - t₀) / (32 * M_st)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 16 := by field_simp [hΔ₁.ne', (by linarith : M_st ≠ 0)]; ring
  have hδ_d2 : (2 * M_st / (t₂ - t₁)) * δ ≤ 1 / 16 := by
    have hle : δ ≤ (t₂ - t₁) / (32 * M_st) := (min_le_right _ _).trans (min_le_right _ _)
    calc (2 * M_st / (t₂ - t₁)) * δ
        ≤ (2 * M_st / (t₂ - t₁)) * ((t₂ - t₁) / (32 * M_st)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 16 := by field_simp [hΔ₂.ne', (by linarith : M_st ≠ 0)]; ring
  let h_base : ℝ → Vec3 := fun t =>
    y'₁ + (t - t₁) • w₁ + (smoothRamp4 δ (t - t₁)) • (w₂ - w₁)
  let e₀ : Vec3 := y'₀ - h_base t₀
  let e₂ : Vec3 := y'₂ - h_base t₂
  let φ₀ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))
  let φ₂ : ℝ → ℝ := fun t => Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))
  let σ : ℝ → Vec3 := fun t => h_base t + φ₀ t • e₀ + φ₂ t • e₂
  have hh_approx : ∀ t : ℝ, ‖h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ ≤ δ := by
    intro t; dsimp [h_base, brokenSpatialLine4]
    split_ifs with hle
    · have heq : ((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀) = (t - t₁) • w₁ := by
        dsimp [w₁]; rw [smul_smul, div_eq_mul_inv]
      rw [heq]
      have hsub : y'₁ + (t - t₁) • w₁ + smoothRamp4 δ (t - t₁) • (w₂ - w₁) -
          (y'₁ + (t - t₁) • w₁) = smoothRamp4 δ (t - t₁) • (w₂ - w₁) := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_smoothRamp4_nonpos hδ_pos (sub_nonpos.mpr hle), norm_nonneg (w₂ - w₁)]
    · push Not at hle
      have heq : ((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁) = (t - t₁) • w₂ := by
        dsimp [w₂]; rw [smul_smul, div_eq_mul_inv]
      rw [heq]
      have hsub : y'₁ + (t - t₁) • w₁ + smoothRamp4 δ (t - t₁) • (w₂ - w₁) -
          (y'₁ + (t - t₁) • w₂) = (smoothRamp4 δ (t - t₁) - (t - t₁)) • (w₂ - w₁) := by
        ext i; simp; ring
      rw [hsub, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_smoothRamp4_sub_nonneg hδ_pos (sub_nonneg.mpr hle.le), norm_nonneg (w₂ - w₁)]
  have he₀_norm : ‖e₀‖ ≤ δ := by
    have hL₀ : brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t₀ = y'₀ := by
      dsimp [brokenSpatialLine4]; simp only [ht₀₁.le, ↓reduceIte]
      have : (t₀ - t₁) / (t₁ - t₀) = -1 := by field_simp [hΔ₁.ne']; ring
      rw [this, neg_one_smul]; abel
    have h1 := hh_approx t₀; rw [hL₀, norm_sub_rev] at h1; exact h1
  have he₂_norm : ‖e₂‖ ≤ δ := by
    have hL₂ : brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t₂ = y'₂ := by
      dsimp [brokenSpatialLine4]; simp only [not_le.mpr ht₁₂, ↓reduceIte, div_self hΔ₂.ne', one_smul]
      abel
    have h1 := hh_approx t₂; rw [hL₂, norm_sub_rev] at h1; exact h1
  have hφ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₀ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hφ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₂ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h_base :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).add
      (((contDiff_smoothRamp4 hδ_pos).comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ :=
    (hh_smooth.add (hφ₀_smooth.smul contDiff_const)).add (hφ₂_smooth.smul contDiff_const)
  have hφ₀_t₀ : φ₀ t₀ = 1 := by dsimp [φ₀]; simp [Real.smoothTransition.zero]
  have hφ₀_zero_ge : ∀ t : ℝ, (t₀ + t₁) / 2 ≤ t → φ₀ t = 0 := by
    intro t ht; dsimp [φ₀]
    have hm1 : (2 / (t₁ - t₀)) * ((t₁ - t₀) / 2) ≤ (2 / (t₁ - t₀)) * (t - t₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hm2 : (2 / (t₁ - t₀)) * ((t₁ - t₀) / 2) = 1 := by field_simp [hΔ₁.ne']
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hφ₂_zero_le : ∀ t : ℝ, t ≤ (t₁ + t₂) / 2 → φ₂ t = 0 := by
    intro t ht; dsimp [φ₂]
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hφ₂_t₂ : φ₂ t₂ = 1 := by
    dsimp [φ₂]
    have h1 : (2 / (t₂ - t₁)) * (t₂ - (t₁ + t₂) / 2) = 1 := by field_simp [hΔ₂.ne']; ring
    rw [h1, Real.smoothTransition.one]
  refine ⟨σ, hσ_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [σ]; rw [hφ₀_t₀, hφ₂_zero_le t₀ (by linarith), one_smul, zero_smul, add_zero]
    dsimp [e₀]; abel
  · dsimp [σ]; rw [hφ₀_zero_ge t₁ (by linarith), hφ₂_zero_le t₁ (by linarith),
      zero_smul, zero_smul, add_zero, add_zero]
    dsimp [h_base]; rw [sub_self, zero_smul, smoothRamp4_zero hδ_pos, zero_smul, add_zero, add_zero]
  · dsimp [σ]; rw [hφ₀_zero_ge t₂ (by linarith), hφ₂_t₂, zero_smul, one_smul, add_zero]
    dsimp [e₂]; abel
  · intro t
    let θ : ℝ := deriv (smoothRamp4 δ) (t - t₁)
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := deriv_smoothRamp4_mem_Icc hδ_pos (t - t₁)
    have hdh : HasDerivAt h_base (w₁ + θ • (w₂ - w₁)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x - t₁) • w₁) w₁ t := by
        simpa using ((hasDerivAt_id t).sub_const t₁).smul_const w₁
      have h2 : HasDerivAt (fun x : ℝ => smoothRamp4 δ (x - t₁)) θ t := by
        have hr : HasDerivAt (smoothRamp4 δ) θ (t - t₁) :=
          ((contDiff_smoothRamp4 hδ_pos).differentiable (by simp) (t - t₁)).hasDerivAt
        have hc := hr.comp t ((hasDerivAt_id t).sub_const t₁)
        rw [mul_one] at hc
        exact hc
      exact (h1.const_add y'₁).add (h2.smul_const (w₂ - w₁))
    have hdφ₀ : HasDerivAt φ₀
        (-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) t := by
      have hlin : HasDerivAt (fun x : ℝ => (2 / (t₁ - t₀)) * (x - t₀)) (2 / (t₁ - t₀)) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (2 / (t₁ - t₀))
      have hst : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))
          ((2 / (t₁ - t₀)) * (t - t₀)) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hneg := (hasDerivAt_const t (1 : ℝ)).sub (hst.comp t hlin)
      have hval : 0 - deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)) * (2 / (t₁ - t₀)) =
          -((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))) := by ring
      rwa [hval] at hneg
    have hdφ₂ : HasDerivAt φ₂
        ((2 / (t₂ - t₁)) *
          deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) t := by
      have hlin : HasDerivAt (fun x : ℝ => (2 / (t₂ - t₁)) * (x - (t₁ + t₂) / 2))
          (2 / (t₂ - t₁)) t := by
        simpa using ((hasDerivAt_id t).sub_const ((t₁ + t₂) / 2)).const_mul (2 / (t₂ - t₁))
      have hst : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2)))
          ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2)) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := hst.comp t hlin
      rwa [mul_comm] at hcomp
    have hdσ : HasDerivAt σ
        ((w₁ + θ • (w₂ - w₁)) +
          (-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀ +
          ((2 / (t₂ - t₁)) *
            deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂) t :=
      (hdh.add (hdφ₀.smul_const e₀)).add (hdφ₂.smul_const e₂)
    rw [hdσ.deriv]
    have hconv_eq : w₁ + θ • (w₂ - w₁) = (1 - θ) • w₁ + θ • w₂ := by ext i; simp; ring
    have hconv_norm : ‖w₁ + θ • (w₂ - w₁)‖ ≤ 5 / 8 := by
      rw [hconv_eq]
      calc ‖(1 - θ) • w₁ + θ • w₂‖ ≤ ‖(1 - θ) • w₁‖ + ‖θ • w₂‖ := norm_add_le _ _
        _ = (1 - θ) * ‖w₁‖ + θ * ‖w₂‖ := by
            have hn1 : ‖(1 - θ) • w₁‖ = (1 - θ) * ‖w₁‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
            have hn2 : ‖θ • w₂‖ = θ * ‖w₂‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
            rw [hn1, hn2]
        _ ≤ (1 - θ) * (5 / 8) + θ * (5 / 8) :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁_norm (by linarith [hθ.2]))
              (mul_le_mul_of_nonneg_left hw₂_norm hθ.1)
        _ = 5 / 8 := by ring
    have hb1 : ‖(-((2 / (t₁ - t₀)) *
        deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / (t₁ - t₀))]
      calc (2 / (t₁ - t₀)) * |deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))| * ‖e₀‖
          ≤ ((2 / (t₁ - t₀)) * M_st) * δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hM_st _) (by positivity))
              he₀_norm (norm_nonneg _) (by positivity)
        _ = (2 * M_st / (t₁ - t₀)) * δ := by ring
        _ ≤ 1 / 16 := hδ_d1
    have hb2 : ‖((2 / (t₂ - t₁)) *
        deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / (t₂ - t₁))]
      calc (2 / (t₂ - t₁)) *
            |deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))| * ‖e₂‖
          ≤ ((2 / (t₂ - t₁)) * M_st) * δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hM_st _) (by positivity))
              he₂_norm (norm_nonneg _) (by positivity)
        _ = (2 * M_st / (t₂ - t₁)) * δ := by ring
        _ ≤ 1 / 16 := hδ_d2
    linarith [norm_add_le
      ((w₁ + θ • (w₂ - w₁)) + (-((2 / (t₁ - t₀)) *
        deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀)
      (((2 / (t₂ - t₁)) *
        deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂),
      norm_add_le (w₁ + θ • (w₂ - w₁))
        ((-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀)]
  · intro t
    have hφ₀_bd : |φ₀ t| ≤ 1 := by
      dsimp [φ₀]; rw [abs_le]
      exact ⟨by linarith [Real.smoothTransition.le_one ((2 / (t₁ - t₀)) * (t - t₀))],
        by linarith [Real.smoothTransition.nonneg ((2 / (t₁ - t₀)) * (t - t₀))]⟩
    have hφ₂_bd : |φ₂ t| ≤ 1 := by
      dsimp [φ₂]; rw [abs_le]
      exact ⟨by linarith [Real.smoothTransition.nonneg ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))],
        Real.smoothTransition.le_one _⟩
    by_cases hle : t ≤ t₁
    · dsimp [σ]; rw [hφ₂_zero_le t (by linarith), zero_smul, add_zero]
      have hsplit : h_base t + φ₀ t • e₀ - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t =
          (h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) + φ₀ t • e₀ := by abel
      rw [hsplit]
      have h1 : ‖φ₀ t • e₀‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg e₀, he₀_norm, hφ₀_bd]
      linarith [norm_add_le (h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) (φ₀ t • e₀),
        hh_approx t]
    · push Not at hle
      dsimp [σ]; rw [hφ₀_zero_ge t (by linarith), zero_smul, add_zero]
      have hsplit : h_base t + φ₂ t • e₂ - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t =
          (h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) + φ₂ t • e₂ := by abel
      rw [hsplit]
      have h1 : ‖φ₂ t • e₂‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg e₂, he₂_norm, hφ₂_bd]
      linarith [norm_add_le (h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) (φ₂ t • e₂),
        hh_approx t]

lemma reparam_spatial_curve_on_unit4
    {t₀ t₂ : ℝ} (ht : t₀ < t₂) {σ : ℝ → Vec3}
    (hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ)
    (hσ_slope : ∀ t : ℝ, ‖deriv σ t‖ ≤ 3 / 4) :
    ∃ α : ℝ → Vec4,
      (∀ u : ℝ, α u = joinTimeSpatial4 (t₀ + u * (t₂ - t₀)) (σ (t₀ + u * (t₂ - t₀)))) ∧
      ContDiff ℝ (⊤ : ℕ∞) α ∧
      α 0 = joinTimeSpatial4 t₀ (σ t₀) ∧
      α 1 = joinTimeSpatial4 t₂ (σ t₂) ∧
      (∀ t₁ ∈ Set.Icc t₀ t₂,
        (t₁ - t₀) / (t₂ - t₀) ∈ Set.Icc (0 : ℝ) 1 ∧
          α ((t₁ - t₀) / (t₂ - t₀)) = joinTimeSpatial4 t₁ (σ t₁)) ∧
      (∀ u : ℝ,
        0 < (deriv α u) 0 ∧
          ‖spatialProj4 (deriv α u)‖ ≤ (5 / 6 : ℝ) * (deriv α u) 0) := by
  have hΔ : 0 < t₂ - t₀ := sub_pos.mpr ht
  let τ : ℝ → ℝ := fun u => t₀ + u * (t₂ - t₀)
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  let α : ℝ → Vec4 := fun u => joinTimeSpatial4 (τ u) (σ (τ u))
  have hα_eq : α = fun u => joinTimeSpatialCLE4 (τ u, σ (τ u)) := rfl
  have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α := by
    rw [hα_eq]; exact joinTimeSpatialCLE4.contDiff.comp (hτ_smooth.prodMk (hσ_smooth.comp hτ_smooth))
  refine ⟨α, fun _ => rfl, hα_smooth, by dsimp [α, τ]; simp, ?_, ?_, ?_⟩
  · dsimp [α, τ]
    have h_end : t₀ + 1 * (t₂ - t₀) = t₂ := by ring
    rw [h_end]
  · intro t₁ ht₁
    refine ⟨⟨div_nonneg (sub_nonneg.mpr ht₁.1) hΔ.le,
      (div_le_one hΔ).mpr (by linarith [ht₁.2])⟩, ?_⟩
    dsimp [α, τ]
    have ht1_eq : t₀ + ((t₁ - t₀) / (t₂ - t₀)) * (t₂ - t₀) = t₁ := by
      rw [div_mul_cancel₀ _ hΔ.ne']; ring
    rw [ht1_eq]
  · intro u
    have hdτ : HasDerivAt τ (t₂ - t₀) u := by
      have hc := ((hasDerivAt_id u).mul_const (t₂ - t₀)).const_add t₀
      have h1m : (1 : ℝ) * (t₂ - t₀) = t₂ - t₀ := one_mul _
      rw [h1m] at hc
      exact hc
    have hdσ : HasDerivAt (fun x => σ (τ x)) ((t₂ - t₀) • deriv σ (τ u)) u :=
      ((hσ_smooth.differentiable (by simp) (τ u)).hasDerivAt).scomp u hdτ
    have hdσ_raw := ((hσ_smooth.differentiable (by simp) (τ u)).hasDerivAt).scomp u
      (((hasDerivAt_id u).mul_const (t₂ - t₀)).const_add t₀)
    have hp_fd := (((hasDerivAt_id u).mul_const (t₂ - t₀)).const_add t₀).hasFDerivAt.prodMk hdσ_raw.hasFDerivAt
    have hdα := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp u hp_fd).hasDerivAt
    have hdα_eq : deriv α u = joinTimeSpatial4 (t₂ - t₀) ((t₂ - t₀) • deriv σ (τ u)) := by
      have hfn : α = ⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘
          fun x => (t₀ + id x * (t₂ - t₀), (σ ∘ τ) x) := rfl
      rw [hfn, hdα.deriv]
      simp [joinTimeSpatialCLE4]
    rw [hdα_eq, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]
    refine ⟨hΔ, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ]
    have hsl := hσ_slope (τ u)
    nlinarith

/-- Localized `(1 / 500)`-nearly-Minkowski aligned boundary chart and `(7 / 4)`-Lipschitz
first-exit boundary graph `y₀ = f(z)` around `p_ext ∈ kasnerCrushingFutureBoundary4 g T C g_ext ι`. -/
structure FirstExitBoxGraph4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) (p_ext : M_ext) where
  x_star : Vec3
  hx_star : x_star ∈ C.U_sp
  B : LocalCollarBox4 C x_star
  c_al : OpenPartialHomeomorph M_ext Vec4
  hc_al : c_al ∈ IsManifold.maximalAtlas I₄ ∞ M_ext
  ε₀ : ℝ
  R₁ : ℝ
  h₀ : ℝ
  r_sp : ℝ
  x_stem : ℝ → M
  f : Vec3 → ℝ
  hε₀_pos : 0 < ε₀
  hR₁_pos : 0 < R₁
  hh₀_pos : 0 < h₀
  hh₀_ε₀ : 8 * h₀ ≤ ε₀
  hh₀_R₁ : 16 * h₀ ≤ R₁
  hr_sp_def : r_sp = h₀ / 64
  hr_sp_pos : 0 < r_sp
  hp_src : p_ext ∈ c_al.source
  hc_zero : c_al p_ext = 0
  hcyl_target : cylSet4 ε₀ R₁ ⊆ c_al.target
  hM_near : ∀ y ∈ cylSet4 ε₀ R₁, ∀ a b : Fin 4,
    |cMetricInChart4 g_ext c_al y a b - minkowskiMat4 a b| ≤ 1 / 500
  hstem_inner : ∀ y₀ ∈ Set.Ico (-4 * h₀) 0,
    x_stem y₀ ∈ B.innerBox ∧
    ι (x_stem y₀) ∈ c_al.source ∧
    c_al (ι (x_stem y₀)) = joinTimeSpatial4 y₀ 0 ∧
    g_ext.form (ι (x_stem y₀)) (mfderiv I₄ I₄ ι (x_stem y₀) (T.field (x_stem y₀)))
      (AtlasChart.field c_al (basisVec4 0) (ι (x_stem y₀))) < 0
  hstem_tendsto : Tendsto (fun y₀ : ℝ => C.chart (x_stem y₀))
    (nhdsWithin 0 (Set.Iio 0)) (nhds (joinTimeSpatial4 0 x_star))
  hf_zero : f 0 = 0
  hf_lip : ∀ z₁ ∈ Metric.closedBall (0 : Vec3) r_sp,
    ∀ z₂ ∈ Metric.closedBall (0 : Vec3) r_sp,
      |f z₁ - f z₂| ≤ (7 / 4 : ℝ) * ‖z₁ - z₂‖
  hf_bound : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
    |f z| ≤ (7 / 4 : ℝ) * ‖z‖
  hgraph_exit : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
    joinTimeSpatial4 (f z) z ∈ cylSet4 ε₀ R₁ ∧
      c_al.symm (joinTimeSpatial4 (f z) z) ∉ Set.range ι
  hunder_openBox : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
    ∀ y₀ ∈ Set.Ico (-h₀ / 4) (f z),
      joinTimeSpatial4 y₀ z ∈ cylSet4 ε₀ R₁ ∧
      ∃ q ∈ B.openBox,
        ι q = c_al.symm (joinTimeSpatial4 y₀ z) ∧
        g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
          (AtlasChart.field c_al (basisVec4 0) (ι q)) < 0
  hunder_tau_tendsto_zero : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
    ∀ q_fn : ℝ → M,
      (∀ y₀ ∈ Set.Ico (-h₀ / 4) (f z),
        q_fn y₀ ∈ C.chart.source ∧ ι (q_fn y₀) = c_al.symm (joinTimeSpatial4 y₀ z)) →
      Tendsto (fun y₀ : ℝ => (C.chart (q_fn y₀)) 0)
        (nhdsWithin (f z) (Set.Iio (f z))) (nhds 0)

set_option maxHeartbeats 800000 in
/-- **Existence of the Localized `(7 / 4)`-Lipschitz First-Exit Boundary Graph
(`exists_firstExitBoxGraph4`):** -/
theorem exists_firstExitBoxGraph4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (hp_ext : p_ext ∈ kasnerCrushingFutureBoundary4 g T C g_ext ι) :
    Nonempty (FirstExitBoxGraph4 C g_ext ι p_ext) := by
  rcases hp_ext with ⟨hp_not_range, γ, x_star, s₀, hγ_smooth, hγ1, hx_star, hs₀,
    hγ_time, hγ_fut, q_raw, hq_raw, hq_tendsto⟩
  obtain ⟨B⟩ := exists_localCollarBox4 C hx_star
  have hU_in : {y : Vec4 | y 0 < B.T₁ ∧ spatialProj4 y ∈ Metric.ball x_star (B.R_star / 2)} ∈
      nhds (joinTimeSpatial4 0 x_star) := by
    refine ((isOpen_Iio.preimage contDiff_coord0_vec4.continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialProj4)).mem_nhds ?_
    exact ⟨by simp [B.hT₁_pos], by simp [B.hR_pos]⟩
  obtain ⟨δ_s, hδ_s_pos, hδ_s_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hq_tendsto hU_in)
  let s₁ : ℝ := max s₀ (1 - δ_s / 2)
  have hs₁_lt1 : s₁ < 1 := max_lt hs₀.2 (by linarith)
  have hs₀_le_s₁ : s₀ ≤ s₁ := le_max_left _ _
  have hq_inner : ∀ s ∈ Set.Ico s₁ 1, q_raw s ∈ B.innerBox := by
    intro s ⟨hs_lo, hs_hi⟩
    obtain ⟨hsrc_s, _⟩ := hq_raw s ⟨hs₀_le_s₁.trans hs_lo, hs_hi⟩
    have hy_tgt : C.chart (q_raw s) ∈ C.chart.target := C.chart.map_source hsrc_s
    rw [C.htarget] at hy_tgt
    have hdist : s ∈ Metric.ball (1 : ℝ) δ_s := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - δ_s / 2 ≤ s₁ := le_max_right _ _
      linarith
    obtain ⟨hτ_lt, hx_b⟩ := hδ_s_prop ⟨hdist, hs_hi⟩
    exact ⟨hsrc_s, ⟨hy_tgt.1.1, hτ_lt⟩, hx_b⟩
  obtain ⟨c_al, hc_al, ε₀, R₁, σ_γ, hε₀_pos, hR₁_pos, _, hp1_src, hc1_zero,
      hcyl_target, _, hM_near, hσ_cd, hσ_0, hσ_deriv_pos, hσ_range, hσ_axis⟩ :=
    exists_alignedNearlyMinkowskiChart4 g_ext hγ_smooth (hγ_time 1 ⟨zero_le_one, le_rfl⟩)
      isClosed_empty (Set.notMem_empty _) hs₁_lt1
  have hp_src : p_ext ∈ c_al.source := hγ1 ▸ hp1_src
  have hc_zero : c_al p_ext = 0 := hγ1 ▸ hc1_zero
  let h₀ : ℝ := min (ε₀ / 8) (R₁ / 16)
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hh₀_ε₀ : 8 * h₀ ≤ ε₀ := by have : h₀ ≤ ε₀ / 8 := min_le_left _ _; linarith
  have hh₀_R₁ : 16 * h₀ ≤ R₁ := by have : h₀ ≤ R₁ / 16 := min_le_right _ _; linarith
  let r_sp : ℝ := h₀ / 64
  have hr_sp_pos : 0 < r_sp := by dsimp [r_sp]; positivity
  let x_stem : ℝ → M := fun y₀ => q_raw (σ_γ y₀)
  have hstem_tendsto : Tendsto (fun y₀ : ℝ => C.chart (x_stem y₀))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (joinTimeSpatial4 0 x_star)) := by
    have hσ_cont0 : ContinuousAt σ_γ 0 :=
      (hσ_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).continuousAt
    have hσ_nhds : Tendsto σ_γ (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 1 (Set.Iio 1)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by rw [← hσ_0]; exact hσ_cont0.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by linarith : -ε₀ < 0))] with y₀ hy₀_neg hy₀_gt
      exact (hσ_range y₀ ⟨le_of_lt hy₀_gt, hy₀_neg⟩).2
    exact hq_tendsto.comp hσ_nhds
  have hstem_inner : ∀ y₀ ∈ Set.Ico (-4 * h₀) 0,
      x_stem y₀ ∈ B.innerBox ∧
      ι (x_stem y₀) ∈ c_al.source ∧
      c_al (ι (x_stem y₀)) = joinTimeSpatial4 y₀ 0 ∧
      g_ext.form (ι (x_stem y₀)) (mfderiv I₄ I₄ ι (x_stem y₀) (T.field (x_stem y₀)))
        (AtlasChart.field c_al (basisVec4 0) (ι (x_stem y₀))) < 0 := by
    intro y₀ hy₀
    have hy₀_Ico : y₀ ∈ Set.Ico (-ε₀) 0 := ⟨by linarith [hy₀.1], hy₀.2⟩
    have hσ_in : σ_γ y₀ ∈ Set.Ioo s₁ 1 := hσ_range y₀ hy₀_Ico
    have hx_in : x_stem y₀ ∈ B.innerBox := hq_inner (σ_γ y₀) ⟨hσ_in.1.le, hσ_in.2⟩
    have hι_eq : ι (x_stem y₀) = γ (σ_γ y₀) :=
      (hq_raw (σ_γ y₀) ⟨hs₀_le_s₁.trans hσ_in.1.le, hσ_in.2⟩).2
    obtain ⟨hsrc_γ, hc_γ⟩ := hσ_axis y₀ ⟨hy₀_Ico.1, hy₀_Ico.2.le⟩
    refine ⟨hx_in, hι_eq.symm ▸ hsrc_γ, hι_eq.symm ▸ hc_γ, ?_⟩
    have hs_Ico01 : σ_γ y₀ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hs₀.1.trans (hs₀_le_s₁.trans hσ_in.1.le), hσ_in.2⟩
    obtain ⟨x', hx'_eq, hx'_fut⟩ := hγ_fut (σ_γ y₀) hs_Ico01
    have hx'_same : x' = x_stem y₀ := h_ext.injective (hx'_eq.trans hι_eq.symm)
    subst hx'_same
    have hσ_cdAt : ContDiffAt ℝ (⊤ : ℕ∞) σ_γ y₀ :=
      hσ_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩)
    have hσ_mdAt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ_γ y₀ :=
      (contMDiffAt_iff_contDiffAt.mpr hσ_cdAt).mdifferentiableAt (by simp)
    have hcomp_γσ : curveVelocity (I := I₄) (γ ∘ σ_γ) y₀ =
        (deriv σ_γ y₀) • curveVelocity (I := I₄) γ (σ_γ y₀) := by
      have h_eq := mfderiv_comp y₀ (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)) hσ_mdAt
      have h_app : curveVelocity (I := I₄) (γ ∘ σ_γ) y₀ =
          mfderiv 𝓘(ℝ, ℝ) I₄ γ (σ_γ y₀) (fderiv ℝ σ_γ y₀ (1 : ℝ)) := by
        dsimp [curveVelocity]
        rw [h_eq, mfderiv_eq_fderiv]
        rfl
      rw [h_app]
      let one_tg : TangentSpace 𝓘(ℝ, ℝ) (σ_γ y₀) := (1 : ℝ)
      have hd1 : fderiv ℝ σ_γ y₀ (1 : ℝ) = (deriv σ_γ y₀) • one_tg := by
        change fderiv ℝ σ_γ y₀ 1 = deriv σ_γ y₀ * (1 : ℝ)
        rw [mul_one]; rfl
      rw [hd1, map_smul]; rfl
    have hev_axis : (c_al ∘ (γ ∘ σ_γ)) =ᶠ[𝓝 y₀] fun u : ℝ => joinTimeSpatial4 u 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [hy₀.1], hy₀.2⟩ : y₀ ∈ Set.Ioo (-6 * h₀) 0)]
        with u hu
      exact (hσ_axis u ⟨by linarith [hu.1], hu.2.le⟩).2
    have hpush_vel : mfderiv I₄ I₄ c_al (γ (σ_γ y₀)) (curveVelocity (I := I₄) (γ ∘ σ_γ) y₀) =
        basisVec4 0 := by
      have hc_md : MDifferentiableAt I₄ I₄ c_al (γ (σ_γ y₀)) :=
        (contMDiffAt_of_mem_maximalAtlas hc_al hsrc_γ).mdifferentiableAt (by simp)
      have hγσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ (γ ∘ σ_γ) y₀ :=
        (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp y₀ hσ_mdAt
      have hcomp := mfderiv_comp y₀ hc_md hγσ_md
      have h1 : mfderiv I₄ I₄ c_al (γ (σ_γ y₀)) (curveVelocity (I := I₄) (γ ∘ σ_γ) y₀) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (c_al ∘ (γ ∘ σ_γ)) y₀ (1 : ℝ) := by
        dsimp [curveVelocity]
        rw [hcomp]
        rfl
      rw [h1, mfderiv_eq_fderiv]
      change deriv (c_al ∘ (γ ∘ σ_γ)) y₀ = basisVec4 0
      rw [hev_axis.deriv_eq]
      have hlin : HasDerivAt (fun u : ℝ => joinTimeSpatialCLE4 (u, (0 : Vec3)))
          (joinTimeSpatialCLE4 (1, (0 : Vec3))) y₀ :=
        (joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp_hasDerivAt y₀
          ((hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ (0 : Vec3)))
      change deriv (fun u : ℝ => joinTimeSpatialCLE4 (u, (0 : Vec3))) y₀ = basisVec4 0
      rw [hlin.deriv]
      ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatialCLE4, joinTimeSpatial4, basisVec4_apply]
    have hfield_eq : AtlasChart.field c_al (basisVec4 0) (γ (σ_γ y₀)) =
        curveVelocity (I := I₄) (γ ∘ σ_γ) y₀ := by
      obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c_al hc_al hsrc_γ
      apply Jc.injective
      change Jc.toContinuousLinearMap (AtlasChart.field c_al (basisVec4 0) (γ (σ_γ y₀))) =
        Jc.toContinuousLinearMap (curveVelocity (I := I₄) (γ ∘ σ_γ) y₀)
      rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
      rw [AtlasChart.push_field c_al hc_al (basisVec4 0) hsrc_γ, hpush_vel]
    rw [hι_eq, hfield_eq, hcomp_γσ, map_smul, smul_eq_mul, ← hx'_eq]
    exact mul_neg_of_pos_of_neg (hσ_deriv_pos y₀ ⟨hy₀_Ico.1, hy₀_Ico.2.le.trans hε₀_pos.le⟩) hx'_fut
  have h_stepA : ∀ (z₀ : ℝ) (z' : Vec3),
      -h₀ ≤ z₀ → z₀ < 0 → ‖z'‖ ≤ h₀ / 8 → (7 / 4 : ℝ) * ‖z'‖ < -z₀ →
      joinTimeSpatial4 z₀ z' ∈ cylSet4 ε₀ R₁ ∧
        c_al.symm (joinTimeSpatial4 z₀ z') ∈ ι '' B.openBox := by
    intro z₀ z' hz₀_lo hz₀_hi hz'_bd hcone_z
    have hz_cyl : joinTimeSpatial4 z₀ z' ∈ cylSet4 ε₀ R₁ := by
      refine ⟨by rw [joinTimeSpatial4_zero, abs_of_neg hz₀_hi]; linarith,
        by rw [spatialProj4_joinTimeSpatial4]; linarith⟩
    refine ⟨hz_cyl, ?_⟩
    let gap : ℝ := -z₀ - (7 / 4 : ℝ) * ‖z'‖
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let t_top : ℝ := -gap / 4
    have ht_top_neg : t_top < 0 := by dsimp [t_top]; linarith
    have htop_gt_z₀ : z₀ < t_top := by dsimp [t_top, gap]; linarith [norm_nonneg z']
    have hanc_lt_z₀ : -4 * h₀ < z₀ := by linarith
    have hsl1 : ‖z' - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (z₀ - (-4 * h₀)) := by rw [sub_zero]; linarith
    have hsl2 : ‖(0 : Vec3) - z'‖ ≤ (5 / 8 : ℝ) * (t_top - z₀) := by
      rw [zero_sub, norm_neg]; dsimp [t_top, gap]; linarith [norm_nonneg z']
    obtain ⟨σ, hσ_smooth, hσ₀, hσ₁, hσ₂, hσ_slope, hσ_approx⟩ :=
      exists_threePoint_spatial_curve4 hanc_lt_z₀ htop_gt_z₀ hh₀_pos hsl1 hsl2
    obtain ⟨α₁, hα₁_def, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mid, hα₁_cone⟩ :=
      reparam_spatial_curve_on_unit4 (hanc_lt_z₀.trans htop_gt_z₀) hσ_smooth hσ_slope
    obtain ⟨β₀, hβ₀_def, hβ₀_smooth, hβ₀_0, hβ₀_1, _, hβ₀_cone⟩ :=
      reparam_spatial_curve_on_unit4 (hanc_lt_z₀.trans htop_gt_z₀)
        (contDiff_const (c := (0 : Vec3))) (fun _ => by rw [deriv_const, norm_zero]; norm_num)
    obtain ⟨hx_anc_in, hx_anc_src, hc_anc, hT_anc⟩ :=
      hstem_inner (-4 * h₀) ⟨le_rfl, by linarith⟩
    obtain ⟨_, hx_top_src, hc_top, _⟩ :=
      hstem_inner t_top ⟨by dsimp [t_top, gap]; linarith [norm_nonneg z'], ht_top_neg⟩
    have hβ₀_cyl : ∀ u ∈ Set.Icc (0 : ℝ) 1, β₀ u ∈ cylSet4 ε₀ R₁ := by
      intro u hu; rw [hβ₀_def u]
      have htu_lo : -4 * h₀ ≤ -4 * h₀ + u * (t_top - (-4 * h₀)) := by
        linarith [mul_nonneg hu.1 (by linarith : 0 ≤ t_top - (-4 * h₀))]
      have htu_hi : -4 * h₀ + u * (t_top - (-4 * h₀)) ≤ t_top := by
        linarith [mul_le_of_le_one_left (by linarith : 0 ≤ t_top - (-4 * h₀)) hu.2]
      refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4, norm_zero]; exact hR₁_pos⟩
    have hβ₀_range : ∀ u ∈ Set.Icc (0 : ℝ) 1, c_al.symm (β₀ u) ∈ Set.range ι := by
      intro u hu; rw [hβ₀_def u]
      let t_u : ℝ := -4 * h₀ + u * (t_top - (-4 * h₀))
      have htu : t_u ∈ Set.Ico (-4 * h₀) 0 := by
        dsimp [t_u]
        exact ⟨by linarith [mul_nonneg hu.1 (by linarith : 0 ≤ t_top - (-4 * h₀))],
          by linarith [mul_le_of_le_one_left (by linarith : 0 ≤ t_top - (-4 * h₀)) hu.2]⟩
      obtain ⟨_, hx_u_src, hc_u, _⟩ := hstem_inner t_u htu
      change c_al.symm (joinTimeSpatial4 t_u 0) ∈ Set.range ι
      rw [← hc_u, c_al.left_inv hx_u_src]; exact ⟨x_stem t_u, rfl⟩
    have hα₁_cyl : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ cylSet4 ε₀ R₁ := by
      intro u hu; rw [hα₁_def u]
      let t_u : ℝ := -4 * h₀ + u * (t_top - (-4 * h₀))
      have htu_lo : -4 * h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ t_top - (-4 * h₀))]
      have htu_hi : t_u ≤ t_top := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ t_top - (-4 * h₀)) hu.2]
      have hL_bd : ‖brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u‖ ≤ 3 * (h₀ / 8) :=
        norm_brokenSpatialLine4_le hanc_lt_z₀ htop_gt_z₀
          (by rw [norm_zero]; positivity) hz'_bd (by rw [norm_zero]; positivity) htu_lo htu_hi
      have hσ_bd : ‖σ t_u‖ < 2 * h₀ := by
        have hap := hσ_approx t_u
        have htri : ‖σ t_u‖ ≤ ‖σ t_u - brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u‖ +
            ‖brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u‖ := by
          have heq : σ t_u = (σ t_u - brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u) +
              brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u := by abel
          (conv_lhs => rw [heq]); exact norm_add_le _ _
        linarith
      refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; linarith⟩
    have hall := linear_cone_homotopy_mem_openBox4 B h_ext hc_al hcyl_target hM_near
      hx_anc_in hx_anc_src hx_top_src hT_anc hβ₀_smooth hα₁_smooth
      (by rw [hβ₀_0, hc_anc]) (by rw [hβ₀_1, hc_top])
      (by rw [hα₁_0, hσ₀, hc_anc]) (by rw [hα₁_1, hσ₂, hc_top])
      hβ₀_cyl hα₁_cyl hβ₀_range (fun u _ => hβ₀_cone u) (fun u _ => hα₁_cone u)
    obtain ⟨hu_mid, hval_mid⟩ := hα₁_mid z₀ ⟨hanc_lt_z₀.le, htop_gt_z₀.le⟩
    have hmem_mid := hall _ hu_mid
    rwa [hval_mid, hσ₁] at hmem_mid
  obtain ⟨hx_base_in, hx_base_src, hc_base, hT_base⟩ :=
    hstem_inner (-h₀) ⟨by linarith, by linarith⟩
  have h_stepB : ∀ (z₀ T_hi : ℝ) (y'₁ y'₂ : Vec3),
      -h₀ / 8 ≤ z₀ → z₀ ≤ h₀ / 8 → -h₀ / 8 ≤ T_hi → T_hi ≤ h₀ / 8 →
      ‖y'₁‖ ≤ r_sp → ‖y'₂‖ ≤ r_sp →
      z₀ + (7 / 4 : ℝ) * ‖y'₂ - y'₁‖ < T_hi →
      (∀ t ∈ Set.Icc (-h₀ / 4) T_hi, c_al.symm (joinTimeSpatial4 t y'₂) ∈ Set.range ι) →
      c_al.symm (joinTimeSpatial4 z₀ y'₁) ∈ ι '' B.openBox := by
    intro z₀ T_hi y'₁ y'₂ hz₀_lo hz₀_hi hT_lo hT_hi hy'₁ hy'₂ hcone_T hseg_in
    let cp_b := pullbackChart4 h_ext c_al hc_al (x_stem (-h₀))
    have hseg_compact : IsCompact ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) :=
      isCompact_Icc.image (continuous_joinTimeSpatial4.comp (continuous_id.prodMk continuous_const))
    have hseg_sub_cp : ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) ⊆
        cp_b.target := by
      rintro _ ⟨t, ht, rfl⟩
      have htc : joinTimeSpatial4 t y'₂ ∈ cylSet4 ε₀ R₁ :=
        ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hy'₂; linarith⟩
      exact ⟨hcyl_target htc, hseg_in t ht⟩
    obtain ⟨ε_seg, hε_seg_pos, hε_seg_sub⟩ :=
      hseg_compact.exists_thickening_subset_open cp_b.open_target hseg_sub_cp
    let ε_tol0 : ℝ := min (ε_seg / 2) (h₀ / 64)
    have hε_tol0_pos : 0 < ε_tol0 := lt_min (half_pos hε_seg_pos) (by positivity)
    have ht0_b : -h₀ < -h₀ / 4 := by linarith
    have ht1_b : -h₀ / 4 < T_hi := by linarith
    have hsl1_b : ‖y'₂ - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (-h₀ / 4 - (-h₀)) := by
      rw [sub_zero]; dsimp [r_sp] at hy'₂; linarith
    have hsl2_b : ‖y'₂ - y'₂‖ ≤ (5 / 8 : ℝ) * (T_hi - (-h₀ / 4)) := by
      rw [sub_self, norm_zero]; positivity
    obtain ⟨σ_b, hσ_b_smooth, hσ_b0, _, hσ_b2, hσ_b_slope, hσ_b_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_b ht1_b hε_tol0_pos hsl1_b hsl2_b
    obtain ⟨β₀, hβ₀_def, hβ₀_smooth, hβ₀_0, hβ₀_1, _, hβ₀_cone⟩ :=
      reparam_spatial_curve_on_unit4 (ht0_b.trans ht1_b) hσ_b_smooth hσ_b_slope
    have hβ₀_in : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        β₀ u ∈ cylSet4 ε₀ R₁ ∧ c_al.symm (β₀ u) ∈ Set.range ι := by
      intro u hu; rw [hβ₀_def u]
      let t_u : ℝ := -h₀ + u * (T_hi - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ T_hi - (-h₀))]
      have htu_hi : t_u ≤ T_hi := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ T_hi - (-h₀)) hu.2]
      by_cases hmid : t_u ≤ -h₀ / 4
      · have hL_bd : ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ ≤ 3 * r_sp :=
          norm_brokenSpatialLine4_le ht0_b ht1_b (by rw [norm_zero]; exact hr_sp_pos.le)
            hy'₂ hy'₂ htu_lo htu_hi
        have hσ_lt : ‖σ_b t_u‖ < h₀ / 8 := by
          have hap : ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ < h₀ / 64 :=
            (hσ_b_approx t_u).trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ +
              ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ := by
            have heq : σ_b t_u = (σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u) +
                brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u := by abel
            (conv_lhs => rw [heq]); exact norm_add_le _ _
          dsimp [r_sp] at hL_bd; linarith
        obtain ⟨hcyl_u, ⟨q_u, _, hq_u⟩⟩ := h_stepA t_u (σ_b t_u) htu_lo (by linarith)
          hσ_lt.le (by linarith)
        exact ⟨hcyl_u, ⟨q_u, hq_u⟩⟩
      · push Not at hmid
        have hL_eq : brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u = y'₂ := by
          dsimp [brokenSpatialLine4]
          simp only [not_le.mpr hmid, ↓reduceIte, sub_self, smul_zero, add_zero]
        have hap : ‖σ_b t_u - y'₂‖ < ε_seg / 2 := by
          have h1 := hσ_b_approx t_u; rw [hL_eq] at h1
          exact h1.trans_le (min_le_left _ _)
        have hcyl_u : joinTimeSpatial4 t_u (σ_b t_u) ∈ cylSet4 ε₀ R₁ := by
          have h1 : ‖σ_b t_u - y'₂‖ < h₀ / 64 := by
            have h0 := hσ_b_approx t_u; rw [hL_eq] at h0
            exact h0.trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - y'₂‖ + ‖y'₂‖ := by
            have heq : σ_b t_u = (σ_b t_u - y'₂) + y'₂ := by abel
            (conv_lhs => rw [heq]); exact norm_add_le _ _
          refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
            by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hy'₂; linarith⟩
        have hthick : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.thickening ε_seg
            ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨joinTimeSpatial4 t_u y'₂, ⟨t_u, ⟨hmid.le, htu_hi⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hdiff : joinTimeSpatial4 t_u (σ_b t_u) - joinTimeSpatial4 t_u y'₂ =
              joinTimeSpatial4 0 (σ_b t_u - y'₂) := by
            ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]
          rw [hdiff]
          calc ‖joinTimeSpatial4 0 (σ_b t_u - y'₂)‖
              ≤ |0| + ‖σ_b t_u - y'₂‖ := norm_joinTimeSpatial4_le _ _
            _ < ε_seg := by rw [abs_zero]; linarith
        exact ⟨hcyl_u, (hε_seg_sub hthick).2⟩
    have hThi_cyl : joinTimeSpatial4 T_hi y'₂ ∈ cylSet4 ε₀ R₁ :=
      ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hy'₂; linarith⟩
    obtain ⟨x_Thi, hx_Thi_eq⟩ := hseg_in T_hi ⟨by linarith, le_rfl⟩
    have hx_Thi_src : ι x_Thi ∈ c_al.source := by
      rw [hx_Thi_eq]; exact c_al.map_target (hcyl_target hThi_cyl)
    have hc_x_Thi : c_al (ι x_Thi) = joinTimeSpatial4 T_hi y'₂ := by
      rw [hx_Thi_eq, c_al.right_inv (hcyl_target hThi_cyl)]
    have ht0_a : -h₀ < z₀ := by linarith
    have ht1_a : z₀ < T_hi := by linarith [norm_nonneg (y'₂ - y'₁)]
    have hsl1_a : ‖y'₁ - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (z₀ - (-h₀)) := by
      rw [sub_zero]; dsimp [r_sp] at hy'₁; linarith
    have hsl2_a : ‖y'₂ - y'₁‖ ≤ (5 / 8 : ℝ) * (T_hi - z₀) := by linarith [norm_nonneg (y'₂ - y'₁)]
    obtain ⟨σ_a, hσ_a_smooth, hσ_a0, hσ_a1, hσ_a2, hσ_a_slope, hσ_a_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_a ht1_a hh₀_pos hsl1_a hsl2_a
    obtain ⟨α₁, hα₁_def, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mid, hα₁_cone⟩ :=
      reparam_spatial_curve_on_unit4 (ht0_a.trans ht1_a) hσ_a_smooth hσ_a_slope
    have hα₁_cyl : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ cylSet4 ε₀ R₁ := by
      intro u hu; rw [hα₁_def u]
      let t_u : ℝ := -h₀ + u * (T_hi - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ T_hi - (-h₀))]
      have htu_hi : t_u ≤ T_hi := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ T_hi - (-h₀)) hu.2]
      have hL_bd : ‖brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u‖ ≤ 3 * r_sp :=
        norm_brokenSpatialLine4_le ht0_a ht1_a (by rw [norm_zero]; exact hr_sp_pos.le)
          hy'₁ hy'₂ htu_lo htu_hi
      have hσ_bd : ‖σ_a t_u‖ < 2 * h₀ := by
        have hap := hσ_a_approx t_u
        have htri : ‖σ_a t_u‖ ≤ ‖σ_a t_u - brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u‖ +
            ‖brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u‖ := by
          have heq : σ_a t_u = (σ_a t_u - brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u) +
              brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u := by abel
          (conv_lhs => rw [heq]); exact norm_add_le _ _
        dsimp [r_sp] at hL_bd; linarith
      refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; linarith⟩
    have hall := linear_cone_homotopy_mem_openBox4 B h_ext hc_al hcyl_target hM_near
      hx_base_in hx_base_src hx_Thi_src hT_base hβ₀_smooth hα₁_smooth
      (by rw [hβ₀_0, hσ_b0, hc_base]) (by rw [hβ₀_1, hσ_b2, hc_x_Thi])
      (by rw [hα₁_0, hσ_a0, hc_base]) (by rw [hα₁_1, hσ_a2, hc_x_Thi])
      (fun u hu => (hβ₀_in u hu).1) hα₁_cyl (fun u hu => (hβ₀_in u hu).2)
      (fun u _ => hβ₀_cone u) (fun u _ => hα₁_cone u)
    obtain ⟨hu_mid, hval_mid⟩ := hα₁_mid z₀ ⟨ht0_a.le, ht1_a.le⟩
    have hmem_mid := hall _ hu_mid
    rwa [hval_mid, hσ_a1] at hmem_mid
  let cp₀ := pullbackChart4 h_ext c_al hc_al (x_stem (-h₀))
  let E : Vec3 → Set ℝ := fun z =>
    {t ∈ Set.Icc (-h₀ / 4) (h₀ / 8) | c_al.symm (joinTimeSpatial4 t z) ∉ Set.range ι}
  let f : Vec3 → ℝ := fun z => sInf (E z)
  have hc_symm_zero_not : c_al.symm 0 ∉ Set.range ι := by
    rw [← hc_zero, c_al.left_inv hp_src]; exact hp_not_range
  have hE_props : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
      IsCompact (E z) ∧ (E z).Nonempty ∧
      f z ∈ E z ∧
      -(7 / 4 : ℝ) * ‖z‖ ≤ f z ∧ f z ≤ (7 / 4 : ℝ) * ‖z‖ ∧
      ∀ t ∈ Set.Ico (-h₀ / 4) (f z), c_al.symm (joinTimeSpatial4 t z) ∈ Set.range ι := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hline_cyl : ∀ t ∈ Set.Icc (-h₀ / 4) (h₀ / 8),
        joinTimeSpatial4 t z ∈ cylSet4 ε₀ R₁ := fun t ht =>
      ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_norm; linarith⟩
    have hE_eq_compl : E z =
        Set.Icc (-h₀ / 4) (h₀ / 8) \
          ((fun t : ℝ => joinTimeSpatial4 t z) ⁻¹' cp₀.target) := by
      ext t; simp only [E, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_preimage]
      exact ⟨fun ⟨ht, hnot⟩ => ⟨ht, fun hcp => hnot hcp.2⟩,
        fun ⟨ht, hnot_cp⟩ => ⟨ht, fun hmem => hnot_cp ⟨hcyl_target (hline_cyl t ht), hmem⟩⟩⟩
    have hE_closed : IsClosed (E z) := by
      rw [hE_eq_compl]
      exact isClosed_Icc.sdiff
        (cp₀.open_target.preimage (continuous_joinTimeSpatial4.comp
          (continuous_id.prodMk continuous_const)))
    have hE_comp : IsCompact (E z) := isCompact_Icc.of_isClosed_subset hE_closed fun _ ht => ht.1
    have hE_hit_le : ∀ T_hi : ℝ, (7 / 4 : ℝ) * ‖z‖ < T_hi → T_hi ≤ h₀ / 8 →
        ∃ t ∈ E z, t ≤ T_hi := by
      intro T_hi hT_gt hT_le
      by_contra hno; push Not at hno
      have hseg : ∀ t ∈ Set.Icc (-h₀ / 4) T_hi,
          c_al.symm (joinTimeSpatial4 t z) ∈ Set.range ι := by
        intro t ht; by_contra hnot
        exact not_lt_of_ge ht.2 (hno t ⟨⟨ht.1, ht.2.trans hT_le⟩, hnot⟩)
      obtain ⟨q0, _, hq0_eq⟩ := h_stepB 0 T_hi 0 z (by linarith) (by linarith)
        (by linarith [norm_nonneg z]) hT_le (by rw [norm_zero]; exact hr_sp_pos.le) hz_norm
        (by simpa using hT_gt) hseg
      have hj0 : joinTimeSpatial4 0 0 = 0 := by
        ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]
      rw [hj0] at hq0_eq; exact hc_symm_zero_not ⟨q0, hq0_eq⟩
    have h74_lt : (7 / 4 : ℝ) * ‖z‖ < h₀ / 8 := by dsimp [r_sp] at hz_norm; linarith
    obtain ⟨t_ex, ht_ex_E, _⟩ := hE_hit_le (h₀ / 8) h74_lt le_rfl
    have hE_ne : (E z).Nonempty := ⟨t_ex, ht_ex_E⟩
    have hf_mem : f z ∈ E z := hE_closed.csInf_mem hE_ne hE_comp.bddBelow
    have hf_lo : -(7 / 4 : ℝ) * ‖z‖ ≤ f z := by
      apply le_csInf hE_ne
      intro t ⟨ht_Icc, ht_not⟩
      by_contra hlt; push Not at hlt
      obtain ⟨q_t, _, hqt⟩ := (h_stepA t z (by linarith [ht_Icc.1]) (by linarith [norm_nonneg z])
        (by dsimp [r_sp] at hz_norm; linarith) (by linarith)).2
      exact ht_not ⟨q_t, hqt⟩
    have hf_hi : f z ≤ (7 / 4 : ℝ) * ‖z‖ := by
      by_contra hgt; push Not at hgt
      let T_mid : ℝ := min (h₀ / 8) (((7 / 4 : ℝ) * ‖z‖ + f z) / 2)
      obtain ⟨t_hit, ht_hit_E, ht_hit_le⟩ := hE_hit_le T_mid
        (lt_min h74_lt (by linarith)) (min_le_left _ _)
      have : f z ≤ t_hit := csInf_le hE_comp.bddBelow ht_hit_E
      have : T_mid ≤ ((7 / 4 : ℝ) * ‖z‖ + f z) / 2 := min_le_right _ _
      linarith
    have hbelow_in : ∀ t ∈ Set.Ico (-h₀ / 4) (f z),
        c_al.symm (joinTimeSpatial4 t z) ∈ Set.range ι := by
      intro t ⟨ht1, ht2⟩; by_contra hnot
      exact not_lt_of_ge (csInf_le hE_comp.bddBelow ⟨⟨ht1, ht2.le.trans hf_mem.1.2⟩, hnot⟩) ht2
    exact ⟨hE_comp, hE_ne, hf_mem, hf_lo, hf_hi, hbelow_in⟩
  have hf_zero : f 0 = 0 := by
    obtain ⟨_, _, _, hlo, hhi, _⟩ := hE_props 0 (Metric.mem_closedBall_self hr_sp_pos.le)
    rw [norm_zero, mul_zero] at hlo hhi; linarith
  have hf_bound : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp, |f z| ≤ (7 / 4 : ℝ) * ‖z‖ := by
    intro z hz
    obtain ⟨_, _, _, hlo, hhi, _⟩ := hE_props z hz
    rw [abs_le]; exact ⟨by linarith, hhi⟩
  have hf_lip : ∀ z₁ ∈ Metric.closedBall (0 : Vec3) r_sp,
      ∀ z₂ ∈ Metric.closedBall (0 : Vec3) r_sp,
      |f z₁ - f z₂| ≤ (7 / 4 : ℝ) * ‖z₁ - z₂‖ := by
    have hone_side : ∀ z₁ ∈ Metric.closedBall (0 : Vec3) r_sp,
        ∀ z₂ ∈ Metric.closedBall (0 : Vec3) r_sp,
        f z₂ - f z₁ ≤ (7 / 4 : ℝ) * ‖z₂ - z₁‖ := by
      intro z₁ hz₁ z₂ hz₂
      by_contra hgt; push Not at hgt
      have hz₁_n : ‖z₁‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁
      have hz₂_n : ‖z₂‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂
      obtain ⟨_, _, hf₁_E, hf₁_lo, hf₁_hi, _⟩ := hE_props z₁ hz₁
      obtain ⟨_, _, _, hf₂_lo, hf₂_hi, hf₂_below⟩ := hE_props z₂ hz₂
      let T_mid : ℝ := (f z₂ + (f z₁ + (7 / 4 : ℝ) * ‖z₂ - z₁‖)) / 2
      have hT_gt : f z₁ + (7 / 4 : ℝ) * ‖z₂ - z₁‖ < T_mid := by dsimp [T_mid]; linarith
      have hT_lt_f2 : T_mid < f z₂ := by dsimp [T_mid]; linarith
      have hf₁_bds : -h₀ / 8 ≤ f z₁ ∧ f z₁ ≤ h₀ / 8 := by
        dsimp [r_sp] at hz₁_n; exact ⟨by linarith, by linarith⟩
      have hf₂_bds : -h₀ / 8 ≤ f z₂ ∧ f z₂ ≤ h₀ / 8 := by
        dsimp [r_sp] at hz₂_n; exact ⟨by linarith, by linarith⟩
      have hT_bds : -h₀ / 8 ≤ T_mid ∧ T_mid ≤ h₀ / 8 :=
        ⟨by linarith [norm_nonneg (z₂ - z₁)], by linarith⟩
      obtain ⟨q_in, _, hq_in⟩ := h_stepB (f z₁) T_mid z₁ z₂ hf₁_bds.1 hf₁_bds.2
        hT_bds.1 hT_bds.2 hz₁_n hz₂_n hT_gt
        (fun t ht => hf₂_below t ⟨ht.1, ht.2.trans_lt hT_lt_f2⟩)
      exact hf₁_E.2 ⟨q_in, hq_in⟩
    intro z₁ hz₁ z₂ hz₂
    rw [abs_le]
    have h1 := hone_side z₁ hz₁ z₂ hz₂
    have h2 := hone_side z₂ hz₂ z₁ hz₁
    rw [norm_sub_rev z₂ z₁] at h1
    exact ⟨by linarith, by linarith⟩
  have hgraph_exit : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
      joinTimeSpatial4 (f z) z ∈ cylSet4 ε₀ R₁ ∧
        c_al.symm (joinTimeSpatial4 (f z) z) ∉ Set.range ι := by
    intro z hz
    have hz_n : ‖z‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    obtain ⟨_, _, hf_E, hlo, hhi, _⟩ := hE_props z hz
    refine ⟨⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [r_sp] at hz_n; exact ⟨by linarith, by linarith⟩,
      by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_n; linarith⟩, hf_E.2⟩
  have hunder_openBox : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
      ∀ y₀ ∈ Set.Ico (-h₀ / 4) (f z),
        joinTimeSpatial4 y₀ z ∈ cylSet4 ε₀ R₁ ∧
        ∃ q ∈ B.openBox,
          ι q = c_al.symm (joinTimeSpatial4 y₀ z) ∧
          g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
            (AtlasChart.field c_al (basisVec4 0) (ι q)) < 0 := by
    intro z hz y₀ hy₀
    have hz_n : ‖z‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    obtain ⟨_, _, _, hf_lo, hf_hi, hf_below⟩ := hE_props z hz
    have hy₀_cyl : joinTimeSpatial4 y₀ z ∈ cylSet4 ε₀ R₁ :=
      ⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [r_sp] at hz_n; exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
        by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_n; linarith⟩
    refine ⟨hy₀_cyl, ?_⟩
    let T_mid : ℝ := (max (-3 * h₀ / 16) y₀ + f z) / 2
    have hf_ge : -7 * h₀ / 256 ≤ f z := by dsimp [r_sp] at hz_n; linarith
    have hT_mid_gt_q : -h₀ / 4 < T_mid := by dsimp [T_mid]; linarith [le_max_left (-3 * h₀ / 16) y₀]
    have hT_mid_lt_f : T_mid < f z := by
      have : max (-3 * h₀ / 16) y₀ < f z := max_lt (by linarith) hy₀.2
      dsimp [T_mid]; linarith
    have hseg_compact : IsCompact ((fun t : ℝ => joinTimeSpatial4 t z) '' Set.Icc (-h₀ / 4) T_mid) :=
      isCompact_Icc.image (continuous_joinTimeSpatial4.comp (continuous_id.prodMk continuous_const))
    have hseg_sub_cp : ((fun t : ℝ => joinTimeSpatial4 t z) '' Set.Icc (-h₀ / 4) T_mid) ⊆
        cp₀.target := by
      rintro _ ⟨t, ht, rfl⟩
      have htc : joinTimeSpatial4 t z ∈ cylSet4 ε₀ R₁ :=
        ⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [r_sp] at hz_n; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_n; linarith⟩
      exact ⟨hcyl_target htc, hf_below t ⟨ht.1, ht.2.trans_lt hT_mid_lt_f⟩⟩
    obtain ⟨ε_seg, hε_seg_pos, hε_seg_sub⟩ :=
      hseg_compact.exists_thickening_subset_open cp₀.open_target hseg_sub_cp
    let ε_tol0 : ℝ := min (ε_seg / 2) (h₀ / 64)
    have hε_tol0_pos : 0 < ε_tol0 := lt_min (half_pos hε_seg_pos) (by positivity)
    have ht0_b : -h₀ < -h₀ / 4 := by linarith
    have hsl1_b : ‖z - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (-h₀ / 4 - (-h₀)) := by
      rw [sub_zero]; dsimp [r_sp] at hz_n; linarith
    have hsl2_b : ‖z - z‖ ≤ (5 / 8 : ℝ) * (T_mid - (-h₀ / 4)) := by
      rw [sub_self, norm_zero]; positivity
    obtain ⟨σ_b, hσ_b_smooth, hσ_b0, hσ_b1, hσ_b2, hσ_b_slope, hσ_b_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_b hT_mid_gt_q hε_tol0_pos hsl1_b hsl2_b
    obtain ⟨α_b, hα_b_def, hα_b_smooth, hα_b0, hα_b1, hα_b_mid, hα_b_cone⟩ :=
      reparam_spatial_curve_on_unit4 (ht0_b.trans hT_mid_gt_q) hσ_b_smooth hσ_b_slope
    have hα_b_in : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        α_b u ∈ cylSet4 ε₀ R₁ ∧ c_al.symm (α_b u) ∈ Set.range ι := by
      intro u hu; rw [hα_b_def u]
      let t_u : ℝ := -h₀ + u * (T_mid - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ T_mid - (-h₀))]
      have htu_hi : t_u ≤ T_mid := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ T_mid - (-h₀)) hu.2]
      by_cases hmid : t_u ≤ -h₀ / 4
      · have hL_bd : ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u‖ ≤ 3 * r_sp :=
          norm_brokenSpatialLine4_le ht0_b hT_mid_gt_q (by rw [norm_zero]; exact hr_sp_pos.le)
            hz_n hz_n htu_lo htu_hi
        have hσ_lt : ‖σ_b t_u‖ < h₀ / 8 := by
          have hap : ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u‖ < h₀ / 64 :=
            (hσ_b_approx t_u).trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u‖ +
              ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u‖ := by
            have heq : σ_b t_u = (σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u) +
                brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u := by abel
            (conv_lhs => rw [heq]); exact norm_add_le _ _
          dsimp [r_sp] at hL_bd; linarith
        obtain ⟨hcyl_u, ⟨q_u, _, hq_u⟩⟩ := h_stepA t_u (σ_b t_u) htu_lo (by linarith)
          hσ_lt.le (by linarith)
        exact ⟨hcyl_u, ⟨q_u, hq_u⟩⟩
      · push Not at hmid
        have hL_eq : brokenSpatialLine4 (-h₀) (-h₀ / 4) T_mid 0 z z t_u = z := by
          dsimp [brokenSpatialLine4]
          simp only [not_le.mpr hmid, ↓reduceIte, sub_self, smul_zero, add_zero]
        have hap : ‖σ_b t_u - z‖ < ε_seg / 2 := by
          have h1 := hσ_b_approx t_u; rw [hL_eq] at h1
          exact h1.trans_le (min_le_left _ _)
        have hcyl_u : joinTimeSpatial4 t_u (σ_b t_u) ∈ cylSet4 ε₀ R₁ := by
          have h1 : ‖σ_b t_u - z‖ < h₀ / 64 := by
            have h0 := hσ_b_approx t_u; rw [hL_eq] at h0
            exact h0.trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - z‖ + ‖z‖ := by
            have heq : σ_b t_u = (σ_b t_u - z) + z := by abel
            (conv_lhs => rw [heq]); exact norm_add_le _ _
          refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [r_sp] at hz_n; exact ⟨by linarith, by linarith⟩,
            by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_n; linarith⟩
        have hthick : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.thickening ε_seg
            ((fun t : ℝ => joinTimeSpatial4 t z) '' Set.Icc (-h₀ / 4) T_mid) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨joinTimeSpatial4 t_u z, ⟨t_u, ⟨hmid.le, htu_hi⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hdiff : joinTimeSpatial4 t_u (σ_b t_u) - joinTimeSpatial4 t_u z =
              joinTimeSpatial4 0 (σ_b t_u - z) := by
            ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]
          rw [hdiff]
          calc ‖joinTimeSpatial4 0 (σ_b t_u - z)‖
              ≤ |0| + ‖σ_b t_u - z‖ := norm_joinTimeSpatial4_le _ _
            _ < ε_seg := by rw [abs_zero]; linarith
        exact ⟨hcyl_u, (hε_seg_sub hthick).2⟩
    have hTmid_cyl : joinTimeSpatial4 T_mid z ∈ cylSet4 ε₀ R₁ :=
      ⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [r_sp] at hz_n; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_n; linarith⟩
    obtain ⟨x_Tmid, hx_Tmid_eq⟩ := hf_below T_mid ⟨hT_mid_gt_q.le, hT_mid_lt_f⟩
    have hx_Tmid_src : ι x_Tmid ∈ c_al.source := by
      rw [hx_Tmid_eq]; exact c_al.map_target (hcyl_target hTmid_cyl)
    have hc_x_Tmid : c_al (ι x_Tmid) = joinTimeSpatial4 T_mid z := by
      rw [hx_Tmid_eq, c_al.right_inv (hcyl_target hTmid_cyl)]
    obtain ⟨β_b, _, _, _, hβ_b_p⟩ := lift_nearlyMinkowski_curve_to_openBox4 B h_ext hc_al
      (isOpen_cylSet4 ε₀ R₁) hcyl_target hM_near hx_base_in hx_base_src hx_Tmid_src hT_base
      hα_b_smooth (fun u hu => (hα_b_in u hu).1) (by rw [hα_b0, hσ_b0, hc_base])
      (by rw [hα_b1, hσ_b2, hc_x_Tmid]) (fun u hu => (hα_b_in u hu).2) (fun u _ => hα_b_cone u)
    obtain ⟨hu_q, hval_q⟩ := hα_b_mid (-h₀ / 4) ⟨ht0_b.le, hT_mid_gt_q.le⟩
    rw [hσ_b1] at hval_q
    let u_q : ℝ := (-h₀ / 4 - -h₀) / (T_mid - -h₀)
    obtain ⟨hι_qm, hbox_qm, _, _, _, hT_qm⟩ := hβ_b_p u_q hu_q
    rw [hval_q] at hι_qm
    rcases eq_or_lt_of_le hy₀.1 with hy₀_eq | hy₀_gt
    · rw [← hy₀_eq]; exact ⟨β_b u_q, hbox_qm, hι_qm, hT_qm⟩
    · have hq_openBox : c_al.symm (joinTimeSpatial4 y₀ z) ∈ ι '' B.openBox := by
        by_cases hy8 : y₀ < -h₀ / 8
        · exact (h_stepA y₀ z (by linarith [hy₀.1]) (by linarith)
            (by dsimp [r_sp] at hz_n; linarith) (by dsimp [r_sp] at hz_n; linarith)).2
        · push Not at hy8
          have hT_lt : y₀ < T_mid := by
            have : max (-3 * h₀ / 16) y₀ = y₀ := max_eq_right (by linarith)
            dsimp [T_mid]; rw [this]; linarith [hy₀.2]
          exact h_stepB y₀ T_mid z z hy8 (by dsimp [r_sp] at hz_n; linarith [hy₀.2])
            (by linarith) (by dsimp [r_sp] at hz_n; linarith) hz_n hz_n
            (by rw [sub_self, norm_zero, mul_zero, add_zero]; exact hT_lt)
            (fun t ht => hf_below t ⟨ht.1, ht.2.trans_lt hT_mid_lt_f⟩)
      obtain ⟨q_y, hq_y_box, hq_y_eq⟩ := hq_openBox
      refine ⟨q_y, hq_y_box, hq_y_eq, ?_⟩
      let cp_m := pullbackChart4 h_ext c_al hc_al (β_b u_q)
      have hcp_m : cp_m ∈ IsManifold.maximalAtlas I₄ ∞ M :=
        pullbackChart4_mem_maximalAtlas h_ext c_al hc_al (β_b u_q)
      let α_v : ℝ → Vec4 := fun u => joinTimeSpatial4 (-h₀ / 4 + u * (y₀ - (-h₀ / 4))) z
      have hα_v_smooth : ContDiff ℝ (⊤ : ℕ∞) α_v := by
        have heq : α_v = fun u => joinTimeSpatialCLE4 (-h₀ / 4 + u * (y₀ - (-h₀ / 4)), z) := rfl
        rw [heq]
        exact joinTimeSpatialCLE4.contDiff.comp
          ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const)
      have hα_v_in : ∀ u ∈ Set.Icc (0 : ℝ) 1, α_v u ∈ cylSet4 ε₀ R₁ ∩ cp_m.target := by
        intro u hu
        let t_u : ℝ := -h₀ / 4 + u * (y₀ - (-h₀ / 4))
        have htu : t_u ∈ Set.Ico (-h₀ / 4) (f z) := by
          dsimp [t_u]
          exact ⟨by linarith [mul_nonneg hu.1 (by linarith : 0 ≤ y₀ - (-h₀ / 4))],
            by linarith [mul_le_of_le_one_left (by linarith : 0 ≤ y₀ - (-h₀ / 4)) hu.2, hy₀.2]⟩
        have hcyl_tu : joinTimeSpatial4 t_u z ∈ cylSet4 ε₀ R₁ :=
          ⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [r_sp] at hz_n; exact ⟨by linarith [htu.1], by linarith [htu.2]⟩,
            by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_n; linarith⟩
        exact ⟨hcyl_tu, hcyl_target hcyl_tu, hf_below t_u htu⟩
      let β_v : ℝ → M := fun u => cp_m.symm (α_v u)
      have hβ_v_cont : ContinuousOn β_v (Set.Icc (0 : ℝ) 1) :=
        cp_m.continuousOn_symm.comp hα_v_smooth.continuous.continuousOn fun u hu => (hα_v_in u hu).2
      let φ_v : ℝ → ℝ := fun u =>
        g_ext.form (ι (β_v u)) (mfderiv I₄ I₄ ι (β_v u) (T.field (β_v u)))
          (AtlasChart.field c_al (basisVec4 0) (ι (β_v u)))
      have hβ_v_ι : ∀ u ∈ Set.Icc (0 : ℝ) 1, ι (β_v u) = c_al.symm (α_v u) := fun u hu =>
        pullbackChart4_symm_ι h_ext c_al hc_al (β_b u_q) (hα_v_in u hu).2
      have hφ_v_cont : ContinuousOn φ_v (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
        rintro ⟨u, hu⟩
        have hβu_src : β_v u ∈ cp_m.source := cp_m.map_target (hα_v_in u hu).2
        let v_T : Set.Icc (0 : ℝ) 1 → Vec4 := fun r => mvfderiv I₄ cp_m (β_v r.1) (T.field (β_v r.1))
        have hvT_cont : ContinuousAt v_T ⟨u, hu⟩ := by
          let secT : Set.Icc (0 : ℝ) 1 → TangentBundle I₄ M :=
            fun r => TotalSpace.mk' Vec4 (β_v r.1) (T.field (β_v r.1))
          have hsec_cont : Continuous secT :=
            T.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hβ_v_cont)
          have htm_cont : ContinuousAt (tangentMap I₄ I₄ cp_m) (secT ⟨u, hu⟩) :=
            ((contMDiffAt_of_mem_maximalAtlas hcp_m hβu_src).contMDiffAt_tangentMap
              (m := 0) (by simp)).continuousAt
          have hsnd_cont : Continuous (fun w : TangentBundle I₄ Vec4 => w.2) :=
            (contMDiff_snd_tangentBundle_modelSpace (n := 1) Vec4 I₄).continuous
          have hvT_eq : v_T = fun r => (tangentMap I₄ I₄ cp_m (secT r)).2 := by ext r; rfl
          rw [hvT_eq]
          exact hsnd_cont.continuousAt.comp (htm_cont.comp hsec_cont.continuousAt)
        have hφ_eq : (Set.Icc (0 : ℝ) 1).domRestrict φ_v = fun r =>
            ∑ a : Fin 4, cMetricInChart4 g_ext c_al (α_v r.1) a 0 * v_T r a := by
          ext r
          have hβr_src : β_v r.1 ∈ cp_m.source := cp_m.map_target (hα_v_in r.1 r.2).2
          have hT_frame : T.field (β_v r.1) = AtlasChart.field cp_m (v_T r) (β_v r.1) :=
            (AtlasConnection.frame_velocity cp_m hcp_m (β_v r.1) hβr_src (T.field (β_v r.1))).symm
          have hpush_T : mfderiv I₄ I₄ ι (β_v r.1) (T.field (β_v r.1)) =
              AtlasChart.field c_al (v_T r) (c_al.symm (α_v r.1)) := by
            rw [hT_frame, mfderiv_ι_field_pullbackChart4 h_ext c_al hc_al (β_b u_q) hβr_src (v_T r),
              hβ_v_ι r.1 r.2]
          change φ_v r.1 = _
          dsimp [φ_v]; rw [hpush_T]
          conv_lhs => rw [hβ_v_ι r.1 r.2]
          rw [cMetricInChart4_form_field4 g_ext c_al (hcyl_target (hα_v_in r.1 r.2).1) (v_T r) (basisVec4 0)]
          refine Finset.sum_congr rfl fun a _ => by simp [basisVec4_apply]
        rw [hφ_eq]
        have hterm : ∀ a : Fin 4,
            ContinuousAt (fun r : Set.Icc (0 : ℝ) 1 =>
              cMetricInChart4 g_ext c_al (α_v r.1) a 0 * v_T r a) ⟨u, hu⟩ := fun a => by
          have hM_a0 : ContinuousAt (fun r : Set.Icc (0 : ℝ) 1 => cMetricInChart4 g_ext c_al (α_v r.1) a 0) ⟨u, hu⟩ :=
            ContinuousAt.comp (g := fun y : Vec4 => cMetricInChart4 g_ext c_al y a 0)
              (f := fun r : Set.Icc (0 : ℝ) 1 => α_v r.1) (x := ⟨u, hu⟩)
              ((cMetricInChart4_continuousOn g_ext c_al hc_al a 0).continuousAt
                (c_al.open_target.mem_nhds (hcyl_target (hα_v_in u hu).1)))
              ((hα_v_smooth.continuous.comp continuous_subtype_val).continuousAt)
          exact hM_a0.mul (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).continuousAt).comp hvT_cont)
        have hsum4 : (fun r : Set.Icc (0 : ℝ) 1 =>
            ∑ a : Fin 4, cMetricInChart4 g_ext c_al (α_v r.1) a 0 * v_T r a) =
            fun r => ((cMetricInChart4 g_ext c_al (α_v r.1) 0 0 * v_T r 0 +
              cMetricInChart4 g_ext c_al (α_v r.1) 1 0 * v_T r 1) +
              cMetricInChart4 g_ext c_al (α_v r.1) 2 0 * v_T r 2) +
              cMetricInChart4 g_ext c_al (α_v r.1) 3 0 * v_T r 3 := by
          ext r; simp [Fin.sum_univ_four, add_assoc]
        rw [hsum4]
        exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
      have hβ_v0 : β_v 0 = β_b u_q := by
        apply h_ext.injective; rw [hβ_v_ι 0 ⟨le_rfl, zero_le_one⟩]
        have : α_v 0 = joinTimeSpatial4 (-h₀ / 4) z := by dsimp [α_v]; simp
        rw [this, ← hι_qm]
      have hβ_v1 : β_v 1 = q_y := by
        apply h_ext.injective; rw [hβ_v_ι 1 ⟨zero_le_one, le_rfl⟩]
        have : α_v 1 = joinTimeSpatial4 y₀ z := by
          dsimp [α_v]
          have hy_end : -h₀ / 4 + 1 * (y₀ - (-h₀ / 4)) = y₀ := by ring
          rw [hy_end]
        rw [this, ← hq_y_eq]
      have hφ_v0 : φ_v 0 < 0 := by dsimp [φ_v]; rwa [hβ_v0]
      have hφ_v_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ_v u ≠ 0 := by
        intro u hu hzero
        have hT_time : g_ext.form (ι (β_v u)) (mfderiv I₄ I₄ ι (β_v u) (T.field (β_v u)))
            (mfderiv I₄ I₄ ι (β_v u) (T.field (β_v u))) < 0 := by
          rw [h_ext.isometry]; exact T.timelike (β_v u)
        have he0_time : g_ext.form (ι (β_v u)) (AtlasChart.field c_al (basisVec4 0) (ι (β_v u)))
            (AtlasChart.field c_al (basisVec4 0) (ι (β_v u))) < 0 := by
          rw [hβ_v_ι u hu, cMetricInChart4_form_field4 g_ext c_al (hcyl_target (hα_v_in u hu).1)]
          have h0 := (abs_le.mp (hM_near (α_v u) (hα_v_in u hu).1 0 0)).2
          have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
          have hM00 : cMetricInChart4 g_ext c_al (α_v u) 0 0 < 0 := by linarith
          simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
        have he0_ne : AtlasChart.field c_al (basisVec4 0) (ι (β_v u)) ≠ 0 := fun hz0 => by
          simp [hz0] at he0_time
        linarith [continuousMetric_positive_perpendicular g_ext hT_time he0_ne hzero]
      have hφ_v1 : φ_v 1 < 0 := by
        by_contra hnot_neg; push Not at hnot_neg
        have hpos : 0 < φ_v 1 := lt_of_le_of_ne hnot_neg (hφ_v_ne 1 ⟨zero_le_one, le_rfl⟩).symm
        have hmem0 : (0 : ℝ) ∈ φ_v '' Set.Icc (0 : ℝ) 1 :=
          isPreconnected_Icc.intermediate_value ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            hφ_v_cont ⟨hφ_v0.le, hpos.le⟩
        rcases hmem0 with ⟨u, hu, hφu⟩
        exact hφ_v_ne u hu hφu
      dsimp [φ_v] at hφ_v1; rwa [hβ_v1] at hφ_v1
  have hunder_tau_tendsto_zero : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
      ∀ q_fn : ℝ → M,
        (∀ y₀ ∈ Set.Ico (-h₀ / 4) (f z),
          q_fn y₀ ∈ C.chart.source ∧ ι (q_fn y₀) = c_al.symm (joinTimeSpatial4 y₀ z)) →
        Tendsto (fun y₀ : ℝ => (C.chart (q_fn y₀)) 0)
          (nhdsWithin (f z) (Set.Iio (f z))) (nhds 0) := by
    intro z hz q_fn hq_fn
    have hz_n : ‖z‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hf_gt_q : -h₀ / 4 < f z := by
      have hlo := (hE_props z hz).2.2.2.1; dsimp [r_sp] at hz_n; linarith
    have hq_box : ∀ y₀ ∈ Set.Ico (-h₀ / 4) (f z),
        q_fn y₀ ∈ B.openBox ∧
        g_ext.form (ι (q_fn y₀)) (mfderiv I₄ I₄ ι (q_fn y₀) (T.field (q_fn y₀)))
          (AtlasChart.field c_al (basisVec4 0) (ι (q_fn y₀))) < 0 := by
      intro y₀ hy₀
      obtain ⟨_, q', hq'_box, hq'_eq, hq'_T⟩ := hunder_openBox z hz y₀ hy₀
      have hsame : q_fn y₀ = q' := h_ext.injective ((hq_fn y₀ hy₀).2.trans hq'_eq.symm)
      rw [hsame]; exact ⟨hq'_box, hq'_T⟩
    have hray_step : ∀ {y₁ y₂ : ℝ}, -h₀ / 4 ≤ y₁ → y₁ ≤ y₂ → y₂ < f z →
        (C.chart (q_fn y₂)) 0 ≤ (C.chart (q_fn y₁)) 0 ∧
        ‖spatialProj4 (C.chart (q_fn y₂)) - spatialProj4 (C.chart (q_fn y₁))‖ ≤
          (B.C_speed / B.δ₀) *
            (Real.rpow ((C.chart (q_fn y₁)) 0) B.δ₀ - Real.rpow ((C.chart (q_fn y₂)) 0) B.δ₀) := by
      intro y₁ y₂ hy₁ hy₁₂ hy₂
      rcases eq_or_lt_of_le hy₁₂ with rfl | hlt
      · simp
      · have hΔ : 0 < y₂ - y₁ := sub_pos.mpr hlt
        let cp_r := pullbackChart4 h_ext c_al hc_al (q_fn (-h₀ / 4))
        have hcp_r : cp_r ∈ IsManifold.maximalAtlas I₄ ∞ M :=
          pullbackChart4_mem_maximalAtlas h_ext c_al hc_al (q_fn (-h₀ / 4))
        let α_seg : ℝ → Vec4 := fun u => joinTimeSpatial4 (y₁ + u * (y₂ - y₁)) z
        have hα_seg_smooth : ContDiff ℝ (⊤ : ℕ∞) α_seg := by
          have heq : α_seg = fun u => joinTimeSpatialCLE4 (y₁ + u * (y₂ - y₁), z) := rfl
          rw [heq]
          exact joinTimeSpatialCLE4.contDiff.comp
            ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const)
        let U_seg : Set ℝ := α_seg ⁻¹' (cylSet4 ε₀ R₁ ∩ cp_r.target)
        have hUseg_open : IsOpen U_seg :=
          ((isOpen_cylSet4 ε₀ R₁).inter cp_r.open_target).preimage hα_seg_smooth.continuous
        have hIcc_seg : Set.Icc (0 : ℝ) 1 ⊆ U_seg := by
          intro u hu
          let t_u : ℝ := y₁ + u * (y₂ - y₁)
          have htu : t_u ∈ Set.Ico (-h₀ / 4) (f z) := by
            dsimp [t_u]
            exact ⟨by linarith [mul_nonneg hu.1 hΔ.le],
              by linarith [mul_le_of_le_one_left hΔ.le hu.2]⟩
          obtain ⟨hcyl_tu, q', _, hq'_eq, _⟩ := hunder_openBox z hz t_u htu
          exact ⟨hcyl_tu, hcyl_target hcyl_tu, ⟨q', hq'_eq⟩⟩
        obtain ⟨ε_s, hε_s_pos, hε_s_sub⟩ :=
          isCompact_Icc.exists_thickening_subset_open hUseg_open hIcc_seg
        let δ_s2 : ℝ := ε_s / 2
        have hδ_s2_pos : 0 < δ_s2 := half_pos hε_s_pos
        have hIcc_δ2 : Set.Icc (-δ_s2) (1 + δ_s2) ⊆ U_seg := by
          intro τ hτ; apply hε_s_sub; rw [Metric.mem_thickening_iff]
          by_cases h0 : τ < 0
          · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
            rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [δ_s2] at hτ; linarith [hτ.1]
          · by_cases h1 : 1 < τ
            · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
              rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp [δ_s2] at hτ; linarith [hτ.2]
            · refine ⟨τ, ⟨by linarith, by linarith⟩, ?_⟩; simpa using hε_s_pos
        let α_cl : ℝ → Vec4 := fun τ => α_seg (smoothClampInterval4 δ_s2 τ)
        have hα_cl_smooth : ContDiff ℝ (⊤ : ℕ∞) α_cl :=
          hα_seg_smooth.comp (contDiff_smoothClampInterval4 δ_s2)
        have hα_cl_cp : ∀ τ : ℝ, α_cl τ ∈ cp_r.target := fun τ =>
          (hIcc_δ2 (smoothClampInterval4_mem_Icc hδ_s2_pos τ)).2
        let β_seg : ℝ → M := fun τ => cp_r.symm (α_cl τ)
        obtain ⟨hβ_seg_smooth, hβ_seg_vel⟩ :=
          contMDiff_and_velocity_of_chartCurve4 cp_r hcp_r hα_cl_smooth hα_cl_cp
        change ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β_seg at hβ_seg_smooth
        have hβ_seg_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            β_seg u = q_fn (y₁ + u * (y₂ - y₁)) ∧ deriv α_cl u = deriv α_seg u := by
          intro u hu
          have hu_in : u ∈ Set.Icc (-δ_s2 / 2) (1 + δ_s2 / 2) :=
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hval_α : α_cl u = α_seg u := by
            dsimp [α_cl]; rw [smoothClampInterval4_eq_self hδ_s2_pos hu_in]
          have hev_α : α_cl =ᶠ[𝓝 u] α_seg := by
            filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [hu.1], by linarith [hu.2]⟩ : u ∈ Set.Ioo (-δ_s2 / 2) (1 + δ_s2 / 2))] with τ hτ
            dsimp [α_cl]; rw [smoothClampInterval4_eq_self hδ_s2_pos ⟨hτ.1.le, hτ.2.le⟩]
          have htu : y₁ + u * (y₂ - y₁) ∈ Set.Ico (-h₀ / 4) (f z) :=
            ⟨by linarith [mul_nonneg hu.1 hΔ.le], by linarith [mul_le_of_le_one_left hΔ.le hu.2]⟩
          have hq_eq : β_seg u = q_fn (y₁ + u * (y₂ - y₁)) := by
            apply h_ext.injective
            rw [pullbackChart4_symm_ι h_ext c_al hc_al (q_fn (-h₀ / 4)) (hα_cl_cp u),
              hval_α, (hq_fn _ htu).2]
          exact ⟨hq_eq, hev_α.deriv_eq⟩
        have hderiv_seg : ∀ u : ℝ, deriv α_seg u = (y₂ - y₁) • basisVec4 0 := by
          intro u
          have hd1 := ((hasDerivAt_id u).mul_const (y₂ - y₁)).const_add y₁
          have hp_seg := hd1.hasFDerivAt.prodMk (hasDerivAt_const u z).hasFDerivAt
          have hd := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp u hp_seg).hasDerivAt
          have hd_eq : deriv α_seg u = joinTimeSpatial4 (y₂ - y₁) (0 : Vec3) := by
            have hfn : α_seg = ⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘
                fun x => (y₁ + id x * (y₂ - y₁), z) := rfl
            rw [hfn, hd.deriv]
            simp [joinTimeSpatialCLE4]
          rw [hd_eq]
          ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4, basisVec4_apply]
        have hβ_seg_causal : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            g.form (β_seg u) (curveVelocity (I := I₄) β_seg u) (curveVelocity (I := I₄) β_seg u) < 0 ∧
            g.form (β_seg u) (T.field (β_seg u)) (curveVelocity (I := I₄) β_seg u) < 0 := by
          intro u hu
          have htu : y₁ + u * (y₂ - y₁) ∈ Set.Ico (-h₀ / 4) (f z) :=
            ⟨by linarith [mul_nonneg hu.1 hΔ.le], by linarith [mul_le_of_le_one_left hΔ.le hu.2]⟩
          have hβu_src : β_seg u ∈ cp_r.source := cp_r.map_target (hα_cl_cp u)
          have hpush : mfderiv I₄ I₄ ι (β_seg u) (curveVelocity (I := I₄) β_seg u) =
              (y₂ - y₁) • AtlasChart.field c_al (basisVec4 0) (ι (β_seg u)) := by
            rw [hβ_seg_vel u, mfderiv_ι_field_pullbackChart4 h_ext c_al hc_al (q_fn (-h₀ / 4))
              hβu_src (deriv α_cl u), (hβ_seg_eq u hu).2, hderiv_seg u,
              atlasChart_field_eq_sum4 c_al (ι (β_seg u)) ((y₂ - y₁) • basisVec4 0)]
            simp [basisVec4_apply]
          have hcyl_tu := (hunder_openBox z hz _ htu).1
          have hι_eq : ι (β_seg u) = c_al.symm (joinTimeSpatial4 (y₁ + u * (y₂ - y₁)) z) := by
            rw [(hβ_seg_eq u hu).1, (hq_fn _ htu).2]
          have he0_time : g_ext.form (ι (β_seg u))
              (AtlasChart.field c_al (basisVec4 0) (ι (β_seg u)))
              (AtlasChart.field c_al (basisVec4 0) (ι (β_seg u))) < 0 := by
            rw [hι_eq, cMetricInChart4_form_field4 g_ext c_al (hcyl_target hcyl_tu)]
            have h0 := (abs_le.mp (hM_near _ hcyl_tu 0 0)).2
            have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
            have hM00 : cMetricInChart4 g_ext c_al (joinTimeSpatial4 (y₁ + u * (y₂ - y₁)) z) 0 0 < 0 := by
              linarith
            simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
          have hT_neg : g_ext.form (ι (β_seg u)) (mfderiv I₄ I₄ ι (β_seg u) (T.field (β_seg u)))
              (AtlasChart.field c_al (basisVec4 0) (ι (β_seg u))) < 0 := by
            rw [(hβ_seg_eq u hu).1]; exact (hq_box _ htu).2
          refine ⟨?_, ?_⟩
          · rw [← h_ext.isometry, hpush]
            simp only [map_smul, smul_apply, smul_eq_mul]
            nlinarith [he0_time, sq_pos_of_pos hΔ]
          · rw [← h_ext.isometry, hpush, map_smul, smul_eq_mul]
            exact mul_neg_of_pos_of_neg hΔ hT_neg
        have htu_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, y₁ + u * (y₂ - y₁) ∈ Set.Ico (-h₀ / 4) (f z) :=
          fun u hu => ⟨by linarith [mul_nonneg hu.1 hΔ.le],
            by linarith [mul_le_of_le_one_left hΔ.le hu.2]⟩
        have hst := collarBox_curve_step_bounds4 B hβ_seg_smooth (zero_le_one : (0 : ℝ) ≤ 1)
          (fun u hu => by
            rw [(hβ_seg_eq u hu).1]
            exact (hq_box (y₁ + u * (y₂ - y₁)) (htu_mem u hu)).1.1)
          (fun u hu => by
            rw [(hβ_seg_eq u hu).1]
            have hb := (hq_box (y₁ + u * (y₂ - y₁)) (htu_mem u hu)).1.2.1
            exact ⟨hb.1, hb.2.le⟩)
          (fun u hu => by
            rw [(hβ_seg_eq u hu).1]
            have hb := (hq_box (y₁ + u * (y₂ - y₁)) (htu_mem u hu)).1.2.2
            exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hb))
          hβ_seg_causal
        have h0_eq : β_seg 0 = q_fn y₁ := by rw [(hβ_seg_eq 0 ⟨le_rfl, zero_le_one⟩).1]; simp
        have h1_eq : β_seg 1 = q_fn y₂ := by
          rw [(hβ_seg_eq 1 ⟨zero_le_one, le_rfl⟩).1]
          have hy2_end : y₁ + 1 * (y₂ - y₁) = y₂ := by ring
          rw [hy2_end]
        rw [h0_eq, h1_eq] at hst
        exact ⟨hst.1, hst.2.2⟩
    let τ_ray : ℝ → ℝ := fun y₀ => (C.chart (q_fn y₀)) 0
    have hτ_anti_on : AntitoneOn τ_ray (Set.Ico (-h₀ / 4) (f z)) :=
      fun y₁ hy₁ y₂ hy₂ h12 => (hray_step hy₁.1 h12 hy₂.2).1
    have hτ_pos_on : ∀ y₀ ∈ Set.Ico (-h₀ / 4) (f z), 0 < τ_ray y₀ :=
      fun y₀ hy₀ => (hq_box y₀ hy₀).1.2.1.1
    let S_τ : Set ℝ := τ_ray '' Set.Ico (-h₀ / 4) (f z)
    have hS_ne : S_τ.Nonempty := ⟨τ_ray (-h₀ / 4), -h₀ / 4, ⟨le_rfl, hf_gt_q⟩, rfl⟩
    have hS_bdd : BddBelow S_τ := by
      refine ⟨0, ?_⟩; rintro _ ⟨y₀, hy₀, rfl⟩; exact (hτ_pos_on y₀ hy₀).le
    let τ_lim : ℝ := sInf S_τ
    have hτ_lim_nn : 0 ≤ τ_lim := le_csInf hS_ne (by rintro _ ⟨y₀, hy₀, rfl⟩; exact (hτ_pos_on y₀ hy₀).le)
    have hτ_tend : Tendsto τ_ray (nhdsWithin (f z) (Set.Iio (f z))) (nhds τ_lim) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨v, ⟨y₁, hy₁_mem, rfl⟩, hy₁_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp
        (lt_add_of_pos_right τ_lim hε)
      refine ⟨f z - y₁, sub_pos.mpr hy₁_mem.2, fun y₂ hy₂_lt hy₂_dist => ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy₂_lt)] at hy₂_dist
      have hy₁_le_y₂ : y₁ ≤ y₂ := by linarith
      have hy₂_mem : y₂ ∈ Set.Ico (-h₀ / 4) (f z) := ⟨hy₁_mem.1.trans hy₁_le_y₂, hy₂_lt⟩
      have h_ge : τ_lim ≤ τ_ray y₂ := csInf_le hS_bdd ⟨y₂, hy₂_mem, rfl⟩
      have h_le : τ_ray y₂ ≤ τ_ray y₁ := hτ_anti_on hy₁_mem hy₂_mem hy₁_le_y₂
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_ge)]
      linarith
    have hτ_lim_eq : τ_lim = 0 := by
      by_contra hne0
      have hτ_lim_pos : 0 < τ_lim := lt_of_le_of_ne hτ_lim_nn (Ne.symm hne0)
      let y_k : ℕ → ℝ := fun k => f z - (f z - (-h₀ / 4)) / ((k : ℝ) + 2)
      have hy_k_mem : ∀ k : ℕ, y_k k ∈ Set.Ico (-h₀ / 4) (f z) := by
        intro k
        have hΔf : 0 < f z - (-h₀ / 4) := sub_pos.mpr hf_gt_q
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv_le : (f z - (-h₀ / 4)) / ((k : ℝ) + 2) ≤ (f z - (-h₀ / 4)) / 2 :=
          div_le_div_of_nonneg_left hΔf.le (by norm_num) hk2
        have hdiv_pos : 0 < (f z - (-h₀ / 4)) / ((k : ℝ) + 2) := div_pos hΔf (by positivity)
        dsimp [y_k]; exact ⟨by linarith, by linarith⟩
      have hy_k_mono : Monotone y_k := by
        intro k m hkm; dsimp [y_k]
        have hΔf : 0 ≤ f z - (-h₀ / 4) := (sub_pos.mpr hf_gt_q).le
        have hle : (k : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkm 2
        have hdiv : (f z - (-h₀ / 4)) / ((m : ℝ) + 2) ≤ (f z - (-h₀ / 4)) / ((k : ℝ) + 2) :=
          div_le_div_of_nonneg_left hΔf (by positivity) hle
        linarith
      have hy_k_tend : Tendsto y_k atTop (nhdsWithin (f z) (Set.Iio (f z))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k => (hy_k_mem k).2⟩
        have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
          have heq_inv : (fun k : ℕ => 1 / ((k : ℝ) + 2)) =
              (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
            ext k; dsimp [Function.comp]; congr 1; push_cast; ring
          rw [heq_inv]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun k : ℕ => f z - (f z - (-h₀ / 4)) * (1 / ((k : ℝ) + 2))) atTop
            (nhds (f z - (f z - (-h₀ / 4)) * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
        have heq : y_k = fun k : ℕ => f z - (f z - (-h₀ / 4)) * (1 / ((k : ℝ) + 2)) := by
          ext k; dsimp [y_k]; ring
        rw [heq]; simpa using h1
      have hτ_k_tend : Tendsto (fun k : ℕ => τ_ray (y_k k)) atTop (nhds τ_lim) :=
        hτ_tend.comp hy_k_tend
      let x_k : ℕ → Vec3 := fun k => spatialProj4 (C.chart (q_fn (y_k k)))
      let Ψ : ℝ → ℝ := fun r => (B.C_speed / B.δ₀) * Real.rpow r B.δ₀
      have hΨ_cauchy : CauchySeq (fun k : ℕ => Ψ (τ_ray (y_k k))) := by
        have hcont : ContinuousAt Ψ τ_lim := by
          unfold Ψ; simp only [real_rpow_eq_pow]
          exact continuousAt_const.mul
            (Real.continuousAt_rpow_const τ_lim B.δ₀ (Or.inr B.hδ₀_pos.le))
        exact (hcont.tendsto.comp hτ_k_tend).cauchySeq
      have hx_k_cauchy : CauchySeq x_k := by
        rw [Metric.cauchySeq_iff] at hΨ_cauchy ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hΨ_cauchy ε hε
        refine ⟨N, fun k hk m hm => ?_⟩
        have hq0_box := (hq_box (-h₀ / 4) ⟨le_rfl, hf_gt_q⟩).1
        have hNb := B.hN_bounds _ ⟨hq0_box.2.1.1, hq0_box.2.1.2.le⟩ _
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hq0_box.2.2))
        have hN_pos : 0 < B.N_max := lt_of_lt_of_le B.hN_min_pos (hNb.1.trans hNb.2)
        have hC_pos : 0 < B.C_speed := by
          rw [B.hC_speed_def]; exact div_pos hN_pos (Real.sqrt_pos.mpr B.hlam_min_pos)
        rcases le_total k m with hkm | hmk
        · have hst := hray_step (hy_k_mem k).1 (hy_k_mono hkm) (hy_k_mem m).2
          have hΨ_ge : Ψ (τ_ray (y_k m)) ≤ Ψ (τ_ray (y_k k)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hτ_pos_on _ (hy_k_mem m)).le hst.1 B.hδ₀_pos.le)
              (div_nonneg hC_pos.le B.hδ₀_pos.le)
          rw [dist_comm, dist_eq_norm]
          have hd_Ψ := hN k hk m hm
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hΨ_ge)] at hd_Ψ
          dsimp [Ψ] at hd_Ψ; dsimp [x_k, τ_ray] at hst hd_Ψ ⊢; rw [← mul_sub] at hd_Ψ; linarith [hst.2, hd_Ψ]
        · have hst := hray_step (hy_k_mem m).1 (hy_k_mono hmk) (hy_k_mem k).2
          have hΨ_ge : Ψ (τ_ray (y_k k)) ≤ Ψ (τ_ray (y_k m)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hτ_pos_on _ (hy_k_mem k)).le hst.1 B.hδ₀_pos.le)
              (div_nonneg hC_pos.le B.hδ₀_pos.le)
          rw [dist_eq_norm]
          have hd_Ψ := hN m hm k hk
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hΨ_ge)] at hd_Ψ
          dsimp [Ψ] at hd_Ψ; dsimp [x_k, τ_ray] at hst hd_Ψ ⊢; rw [← mul_sub] at hd_Ψ; linarith [hst.2, hd_Ψ]
      obtain ⟨x_lim, hx_k_tend⟩ := cauchySeq_tendsto_of_complete hx_k_cauchy
      have hx_k_cb : ∀ k : ℕ, x_k k ∈ Metric.closedBall x_star (3 * B.R_star / 4) := fun k =>
        Metric.ball_subset_closedBall (hq_box _ (hy_k_mem k)).1.2.2
      have hx_lim_cb : x_lim ∈ Metric.closedBall x_star (3 * B.R_star / 4) :=
        Metric.isClosed_closedBall.mem_of_tendsto hx_k_tend (Filter.Eventually.of_forall hx_k_cb)
      have hx_lim_U : x_lim ∈ C.U_sp :=
        B.hball_U (Metric.closedBall_subset_closedBall (by linarith [B.hR_pos]) hx_lim_cb)
      have hτ_lim_lt : τ_lim < C.T₀ := by
        have h1 : τ_lim ≤ τ_ray (-h₀ / 4) := csInf_le hS_bdd ⟨-h₀ / 4, ⟨le_rfl, hf_gt_q⟩, rfl⟩
        have h2 : τ_ray (-h₀ / 4) < B.T₁ := (hq_box (-h₀ / 4) ⟨le_rfl, hf_gt_q⟩).1.2.1.2
        exact lt_of_le_of_lt h1 (h2.trans B.hT₁_lt)
      let w_lim : Vec4 := joinTimeSpatial4 τ_lim x_lim
      have hw_lim_tgt : w_lim ∈ C.chart.target := by
        rw [C.htarget]; exact ⟨⟨hτ_lim_pos, hτ_lim_lt⟩, hx_lim_U⟩
      have hw_k_tend : Tendsto (fun k : ℕ => C.chart (q_fn (y_k k))) atTop (nhds w_lim) := by
        have heq : (fun k : ℕ => C.chart (q_fn (y_k k))) =
            fun k : ℕ => joinTimeSpatial4 (τ_ray (y_k k)) (x_k k) := by
          ext k : 1; exact (joinTimeSpatial4_spatialProj4 _).symm
        rw [heq]
        exact continuous_joinTimeSpatial4.continuousAt.tendsto.comp
          (hτ_k_tend.prodMk_nhds hx_k_tend)
      have hq_k_tend : Tendsto (fun k : ℕ => q_fn (y_k k)) atTop (nhds (C.chart.symm w_lim)) := by
        have heq : (fun k : ℕ => q_fn (y_k k)) =
            fun k : ℕ => C.chart.symm (C.chart (q_fn (y_k k))) := by
          ext k; exact (C.chart.left_inv (hq_fn _ (hy_k_mem k)).1).symm
        rw [heq]
        exact ((C.chart.continuousOn_symm.continuousAt
          (C.chart.open_target.mem_nhds hw_lim_tgt)).tendsto.comp hw_k_tend)
      have hι_k_tend : Tendsto (fun k : ℕ => ι (q_fn (y_k k))) atTop
          (nhds (ι (C.chart.symm w_lim))) :=
        h_ext.smooth_emb.continuous.continuousAt.tendsto.comp hq_k_tend
      have hc_k_tend : Tendsto (fun k : ℕ => ι (q_fn (y_k k))) atTop
          (nhds (c_al.symm (joinTimeSpatial4 (f z) z))) := by
        have heq : (fun k : ℕ => ι (q_fn (y_k k))) =
            fun k : ℕ => c_al.symm (joinTimeSpatial4 (y_k k) z) := by
          ext k; exact (hq_fn _ (hy_k_mem k)).2
        rw [heq]
        have hfz_tgt : joinTimeSpatial4 (f z) z ∈ c_al.target :=
          hcyl_target (hgraph_exit z hz).1
        have hy_k_nhds : Tendsto y_k atTop (nhds (f z)) :=
          hy_k_tend.mono_right nhdsWithin_le_nhds
        exact ((c_al.continuousOn_symm.continuousAt
          (c_al.open_target.mem_nhds hfz_tgt)).tendsto.comp
          (continuous_joinTimeSpatial4.continuousAt.tendsto.comp
            (hy_k_nhds.prodMk_nhds tendsto_const_nhds)))
      have heq_ext : c_al.symm (joinTimeSpatial4 (f z) z) = ι (C.chart.symm w_lim) :=
        tendsto_nhds_unique hc_k_tend hι_k_tend
      exact (hgraph_exit z hz).2 ⟨C.chart.symm w_lim, heq_ext.symm⟩
    rwa [hτ_lim_eq] at hτ_tend
  exact ⟨{
    x_star := x_star
    hx_star := hx_star
    B := B
    c_al := c_al
    hc_al := hc_al
    ε₀ := ε₀
    R₁ := R₁
    h₀ := h₀
    r_sp := r_sp
    x_stem := x_stem
    f := f
    hε₀_pos := hε₀_pos
    hR₁_pos := hR₁_pos
    hh₀_pos := hh₀_pos
    hh₀_ε₀ := hh₀_ε₀
    hh₀_R₁ := hh₀_R₁
    hr_sp_def := rfl
    hr_sp_pos := hr_sp_pos
    hp_src := hp_src
    hc_zero := hc_zero
    hcyl_target := hcyl_target
    hM_near := hM_near
    hstem_inner := hstem_inner
    hstem_tendsto := hstem_tendsto
    hf_zero := hf_zero
    hf_lip := hf_lip
    hf_bound := hf_bound
    hgraph_exit := hgraph_exit
    hunder_openBox := hunder_openBox
    hunder_tau_tendsto_zero := hunder_tau_tendsto_zero
  }⟩

end TruthMines.Results.AsymptoticallyKasnerInextendibility
