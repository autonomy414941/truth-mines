module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import TruthMines.VacuumShrinkingEndContinuation.PointwiseBootstrap

/-!
# Synchronous Normal Geodesic Frame and All-Order Jet Continuity at the Tip (Stage IIb)

Implements the second half of **Proof II** (`Construct the regular frame` and
`Retain smoothness for maximality`):

1. **Universal `C^∞` Autonomous ODE Flow (`exists_global_smooth_ode_flow`)**:
   Proves joint `C^∞` smoothness `(s, x) ↦ flow s x` for any globally smooth Lipschitz vector
   field on `EuclideanSpace ℝ (Fin N)` via the Banach-space Implicit Function Theorem
   (`ContDiffAt.contDiffAt_implicitFunction`) on `UnitInterval01 →ᵇ E` (`1 - s • Volterra`
   inverted via `Units.oneSub`) combined with `N`-step autonomous flow iteration, plus smooth
   compact bump cutoffs extending local vector fields from compact subsets of open domains.
2. **20D Geodesic + Parallel Orthonormal Frame Flow (`State20`) and `b_U` Observer Bound**:
   Propagates `(E(s, y), U(s, y), e_1(s, y), e_2(s, y), e_3(s, y))` from a sufficiently late
   low-deformation slice `t = -a` (`a H(-a) ≤ ε_boot`), proving `g4`-Lorentzian orthonormality
   preservation, `b_U = -g4(U, T) = n U^0 ≥ 1`, `d(E^0)/ds = b_U / n ≥ Λ'⁻¹`, and
   `b_U(s) ≤ C_boot * (R / (-E^0(s))) ^ (1 / 10000)`.
3. **Jacobi Nondegeneracy, Global Diffeomorphism `E : 𝒟_full → Ω_0`, and Lipschitz Graph `L(y)`**:
   Integrates the parallel-frame Jacobi equation against `|Rm|_{G_U} ≲ τ^{-0.17}` from Stage IIa
   to establish uniform singular-value bounds on `h'(s, y)`, bounded `|∇U|_{G_U}`, properness and
   multiplicity-one global injectivity/surjectivity over `Ω_0`, uniform `(2 √Λ')`-Lipschitzness of
   the stopping time `L(y)`, unique interior tip `(s_*, y_*)` (`s_* = L(y_*) > 0`, `‖y_*‖ < a`),
   and `C^∞` strictly spacelike exit away from `y_*`.
4. **All-Order `G_U`-Maxwell Energy Bootstrap and Continuous Metric Jets up to `s = L(y)`**:
   Repeats the ranked vacuum Maxwell energy estimates with `U` in place of `T` on shrunk interior
   cones (`κ ↑ 1`) and descends along `U` in the parallel frame to bound `|∇^k Rm|_{G_U}` for all
   `k : ℕ`, then differentiates the parallel-frame Jacobi/connection system to bound and
   continuously extend all synchronous metric derivatives `∂_s^m ∂_y^α h'_{i j}` up to `s = L(y)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Matrix ContDiff NNReal BoundedContinuousFunction

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1A. Smooth Compact Bump Cutoffs and Universal `C^∞` Autonomous ODE Flow -/

/-- For any compact subset `K` of an open set `Ω ⊆ EuclideanSpace ℝ (Fin N)`, there exist an open
neighborhood `U_eq` (`K ⊆ U_eq ⊆ Ω`), a compact support container `K_supp ⊆ Ω`, and a smooth
cutoff `χ : EuclideanSpace ℝ (Fin N) → ℝ` (`ContDiff ℝ (⊤ : ℕ∞) χ`) such that `0 ≤ χ ≤ 1`,
`χ = 1` on `U_eq`, and `χ = 0` outside `K_supp`. -/
lemma exists_smooth_compact_cutoff_euclidean {N : ℕ}
    {K Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω) :
    ∃ (U_eq K_supp : Set (EuclideanSpace ℝ (Fin N))) (χ : EuclideanSpace ℝ (Fin N) → ℝ),
      IsOpen U_eq ∧ K ⊆ U_eq ∧ U_eq ⊆ Ω ∧
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ U_eq, χ x = 1) ∧
      (∀ x, x ∉ K_supp → χ x = 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨δ, hδ_pos, hthick⟩ := hK.exists_cthickening_subset_open hΩ hsub
  have hcover : K ⊆ ⋃ c ∈ K, Metric.ball c (δ / 4) := fun x hx =>
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨S_set, hS_sub, hS_fin, hS_cov⟩ :=
    hK.elim_finite_subcover_image (fun c _ => Metric.isOpen_ball) hcover
  classical
  let S : Finset E := hS_fin.toFinset
  let b : E → E → ℝ := fun c x =>
    (⟨δ / 2, δ, by positivity, by linarith⟩ : ContDiffBump c) x
  have hb_cd : ∀ c : E, ContDiff ℝ (⊤ : ℕ∞) (b c) := fun c => by
    let fb : E → ContDiffBump c := fun _ => ⟨δ / 2, δ, by positivity, by linarith⟩
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : E => fb x x)
    exact ContDiff.contDiffBump (c := fun _ : E => c) (f := fb) (g := id)
      contDiff_const (contDiff_const (c := δ / 2)) (contDiff_const (c := δ)) contDiff_id
  have hb_bounds : ∀ c x, 0 ≤ b c x ∧ b c x ≤ 1 := fun c x =>
    ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
  have hb_one : ∀ c x, x ∈ Metric.closedBall c (δ / 2) → b c x = 1 := fun c x hx =>
    ContDiffBump.one_of_mem_closedBall _ hx
  have hb_zero : ∀ c x, x ∉ Metric.closedBall c δ → b c x = 0 := fun c x hx => by
    have hlt : δ < dist x c := not_le.mp (by simpa [Metric.mem_closedBall] using hx)
    exact ContDiffBump.zero_of_le_dist _ hlt.le
  let χ : E → ℝ := fun x => 1 - ∏ c ∈ S, (1 - b c x)
  let U_eq : Set E := ⋃ c ∈ S, Metric.ball c (δ / 2)
  let K_supp : Set E := ⋃ c ∈ S, Metric.closedBall c δ
  have hU_open : IsOpen U_eq := isOpen_biUnion fun c _ => Metric.isOpen_ball
  have hK_U : K ⊆ U_eq := by
    intro x hx
    rcases mem_iUnion₂.mp (hS_cov hx) with ⟨c, hcS, hxc⟩
    exact mem_iUnion₂.mpr ⟨c, hS_fin.mem_toFinset.mpr hcS,
      Metric.ball_subset_ball (by linarith) hxc⟩
  have hK_supp_cpt : IsCompact K_supp :=
    S.finite_toSet.isCompact_biUnion fun c _ => isCompact_closedBall c δ
  have hK_supp_Ω : K_supp ⊆ Ω := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨c, hcS, hxc⟩
    apply hthick
    exact Metric.mem_cthickening_of_dist_le x c δ K (hS_sub (hS_fin.mem_toFinset.mp hcS))
      (by simpa [Metric.mem_closedBall] using hxc)
  have hU_Ω : U_eq ⊆ Ω := fun x hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hcS, hxc⟩
    exact hK_supp_Ω (mem_iUnion₂.mpr ⟨c, hcS,
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxc)⟩)
  have hprod_cd : ∀ T : Finset E, ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ c ∈ T, (1 - b c x)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℝ)))
    | @insert a T ha ih =>
        have hrw : (fun x => ∏ c ∈ insert a T, (1 - b c x)) =
            fun x => (1 - b a x) * ∏ c ∈ T, (1 - b c x) := by
          ext x; exact Finset.prod_insert ha
        rw [hrw]
        exact ((contDiff_const (c := (1 : ℝ))).sub (hb_cd a)).mul ih
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := (contDiff_const (c := (1 : ℝ))).sub (hprod_cd S)
  have hprod_Icc : ∀ (T : Finset E) (x : E),
      0 ≤ ∏ c ∈ T, (1 - b c x) ∧ ∏ c ∈ T, (1 - b c x) ≤ 1 := by
    intro T x
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ 1 - b a x := sub_nonneg.mpr (hb_bounds a x).2
        have ha1 : 1 - b a x ≤ 1 := sub_le_self 1 (hb_bounds a x).1
        exact ⟨mul_nonneg ha0 ih.1, le_trans (mul_le_of_le_one_left ih.1 ha1) ih.2⟩
  have hχ_bounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := hprod_Icc S x
    dsimp [χ]; constructor <;> linarith
  have hχ_one : ∀ x ∈ U_eq, χ x = 1 := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨c, hcS, hxc⟩
    have h1 : 1 - b c x = 0 := by
      rw [hb_one c x (Metric.ball_subset_closedBall hxc), sub_self]
    have hprod0 : ∏ c' ∈ S, (1 - b c' x) = 0 := Finset.prod_eq_zero hcS h1
    dsimp [χ]; linarith
  have hχ_zero : ∀ x, x ∉ K_supp → χ x = 0 := by
    intro x hx
    have hprod1 : ∏ c ∈ S, (1 - b c x) = 1 := by
      refine Finset.prod_eq_one fun c hcS => ?_
      have hnot : x ∉ Metric.closedBall c δ := fun hmem =>
        hx (mem_iUnion₂.mpr ⟨c, hcS, hmem⟩)
      rw [hb_zero c x hnot, sub_zero]
    dsimp [χ]; linarith
  exact ⟨U_eq, K_supp, χ, hU_open, hK_U, hU_Ω, hK_supp_cpt, hK_supp_Ω,
    hχ_cd, hχ_bounds, hχ_one, hχ_zero⟩

/-- Extends a local `C^∞` vector field `V` on an open set `Ω ⊆ EuclideanSpace ℝ (Fin N)` around a
compact subset `K ⊆ Ω` to a globally `C^∞` vector field `V_ext` with globally bounded Fréchet
derivative that agrees with `V` on an open neighborhood `U_eq` of `K`. -/
lemma exists_global_smooth_extension_on_compact {N : ℕ}
    {K Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω)
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V Ω) :
    ∃ (U_eq : Set (EuclideanSpace ℝ (Fin N)))
      (V_ext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (K_lip : ℝ),
      IsOpen U_eq ∧ K ⊆ U_eq ∧ U_eq ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) V_ext ∧
      (∀ x ∈ U_eq, V_ext x = V x) ∧
      0 ≤ K_lip ∧
      (∀ x, ‖fderiv ℝ V_ext x‖ ≤ K_lip) := by
  obtain ⟨U_eq, K_supp, χ, hU_open, hK_U, hU_Ω, hK_supp_cpt, hK_supp_Ω,
    hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_compact_cutoff_euclidean hK hΩ hsub
  classical
  let V_ext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x => if x ∈ Ω then χ x • V x else 0
  have hV_ext_cd : ContDiff ℝ (⊤ : ℕ∞) V_ext := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hev : V_ext =ᶠ[nhds x] fun y => χ y • V y := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        simp [V_ext, hy]
      exact (hχ_cd.contDiffAt.smul (hV.contDiffAt (hΩ.mem_nhds hx))).congr_of_eventuallyEq hev
    · have hx_not : x ∈ K_suppᶜ := fun hm => hx (hK_supp_Ω hm)
      have hev : V_ext =ᶠ[nhds x] fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
        filter_upwards [hK_supp_cpt.isClosed.isOpen_compl.mem_nhds hx_not] with y hy
        have h0 : χ y = 0 := hχ_zero y hy
        by_cases hyΩ : y ∈ Ω <;> simp [V_ext, hyΩ, h0]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin N)))).congr_of_eventuallyEq hev
  have hV_eq : ∀ x ∈ U_eq, V_ext x = V x := fun x hx => by
    have hxΩ : x ∈ Ω := hU_Ω hx
    simp [V_ext, hxΩ, hχ_one x hx]
  have hzero_outside : ∀ x ∈ K_suppᶜ, fderiv ℝ V_ext x = 0 := by
    intro x hx
    have hev : V_ext =ᶠ[nhds x] fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
      filter_upwards [hK_supp_cpt.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have h0 : χ y = 0 := hχ_zero y hy
      by_cases hyΩ : y ∈ Ω <;> simp [V_ext, hyΩ, h0]
    exact ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N)) x).congr_of_eventuallyEq hev).fderiv
  have hdf_cont : Continuous (fun x => ‖fderiv ℝ V_ext x‖) :=
    (hV_ext_cd.continuous_fderiv (by simp)).norm
  obtain ⟨M, hM⟩ := hK_supp_cpt.exists_bound_of_continuousOn hdf_cont.continuousOn
  let K_lip := max 0 M
  refine ⟨U_eq, V_ext, K_lip, hU_open, hK_U, hU_Ω, hV_ext_cd, hV_eq, le_max_left 0 M, ?_⟩
  intro x
  by_cases hx : x ∈ K_supp
  · have h1 : |‖fderiv ℝ V_ext x‖| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    have h2 : ‖fderiv ℝ V_ext x‖ ≤ M := le_of_abs_le h1
    exact le_trans h2 (le_max_right 0 M)
  · rw [hzero_outside x hx, norm_zero]
    exact le_max_left 0 M

/-- Unit compact time interval `[0, 1]` used for rescaled Picard–Volterra smooth ODE dependence. -/
abbrev UnitInterval01 : Type := Icc (0 : ℝ) 1

/-- Pointwise post-composition `γ ↦ (t ↦ V (γ t))` on `UnitInterval01 →ᵇ ·`. -/
def postcompI01 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : E → F) (hv : Continuous V) : (UnitInterval01 →ᵇ E) → (UnitInterval01 →ᵇ F) :=
  fun γ => BoundedContinuousFunction.mkOfCompact ⟨fun t => V (γ t), hv.comp γ.continuous⟩

/-- Inner continuous linear map `h ↦ (t ↦ A t (h t))` for a fixed `A : UnitInterval01 →ᵇ (E →L[ℝ] F)`. -/
def evalPointwiseApplyI01 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : UnitInterval01 →ᵇ (E →L[ℝ] F)) :
    (UnitInterval01 →ᵇ E) →L[ℝ] (UnitInterval01 →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t => (A t) (h t), Continuous.clm_apply A.continuous h.continuous⟩
      map_add' := fun h₁ h₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact map_add (A t) (h₁ t) (h₂ t)
      map_smul' := fun c h => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact map_smul (A t) c (h t) }
    ‖A‖
    (fun h => by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr
        fun t => ?_
      calc ‖(A t) (h t)‖
          ≤ ‖A t‖ * ‖h t‖ := (A t).le_opNorm (h t)
        _ ≤ ‖A‖ * ‖h‖ :=
            mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t)
              (BoundedContinuousFunction.norm_coe_le_norm h t)
              (norm_nonneg _) (norm_nonneg A))

/-- Continuous bilinear pointwise operator application `(A, h) ↦ (t ↦ A t (h t))` on
`UnitInterval01 →ᵇ ·`. -/
def evalPointwiseI01 (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (UnitInterval01 →ᵇ (E →L[ℝ] F)) →L[ℝ]
      ((UnitInterval01 →ᵇ E) →L[ℝ] (UnitInterval01 →ᵇ F)) :=
  LinearMap.mkContinuous
    { toFun := evalPointwiseApplyI01
      map_add' := fun _ _ => by
        ext h : 1
        exact BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => by
        ext h : 1
        exact BoundedContinuousFunction.ext fun _ => rfl }
    1
    (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mpr
        fun t => ?_
      calc ‖((evalPointwiseApplyI01 A) x) t‖
          = ‖(A t) (x t)‖ := rfl
        _ ≤ ‖A t‖ * ‖x t‖ := (A t).le_opNorm (x t)
        _ ≤ ‖A‖ * ‖x‖ :=
            mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t)
              (BoundedContinuousFunction.norm_coe_le_norm x t) (norm_nonneg _) (norm_nonneg A))

/-- Exact Fréchet derivative of `postcompI01 V` on `UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)`
for any `C^∞` map `V` into any Banach space `F`. -/
lemma hasFDerivAt_postcompI01 {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : EuclideanSpace ℝ (Fin N) → F} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (γ : UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (postcompI01 V hV.continuous)
      (evalPointwiseI01 (EuclideanSpace ℝ (Fin N)) F
        (postcompI01 (fderiv ℝ V) (hV.continuous_fderiv (by simp)) γ)) γ := by
  let E := EuclideanSpace ℝ (Fin N)
  have hdf_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ V) := hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hddf_cont : Continuous (fun x : E => ‖fderiv ℝ (fderiv ℝ V) x‖) :=
    (hdf_cd.continuous_fderiv (by simp)).norm
  let R_ball : ℝ := ‖γ‖ + 1
  have hK_cpt : IsCompact (Metric.closedBall (0 : E) R_ball) := isCompact_closedBall (0 : E) R_ball
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hddf_cont.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hddf_le : ∀ x ∈ Metric.closedBall (0 : E) R_ball, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ M := by
    intro x hx
    have h1 : |‖fderiv ℝ (fderiv ℝ V) x‖| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x hx
    have h2 : ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ M₀ := le_of_abs_le h1
    exact le_trans h2 (le_max_right 0 M₀)
  have hdf_diff : Differentiable ℝ (fderiv ℝ V) := hdf_cd.differentiable (by simp)
  have hV_diff : Differentiable ℝ V := hV.differentiable (by simp)
  have hdf_lip : ∀ x ∈ Metric.closedBall (0 : E) R_ball, ∀ y ∈ Metric.closedBall (0 : E) R_ball,
      ‖fderiv ℝ V y - fderiv ℝ V x‖ ≤ M * ‖y - x‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdf_diff.differentiableAt) hddf_le (convex_closedBall (0 : E) R_ball) hx hy
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : UnitInterval01 →ᵇ E => ‖h‖ ^ 2) ?_ ?_
  · rw [Asymptotics.isBigO_iff]
    refine ⟨M + 1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : UnitInterval01 →ᵇ E) zero_lt_one] with h hh
    have hh_lt1 : ‖h‖ < 1 := by simpa using hh
    show ‖postcompI01 V hV.continuous (γ + h) - postcompI01 V hV.continuous γ -
        (evalPointwiseI01 E F (postcompI01 (fderiv ℝ V)
          (hV.continuous_fderiv (by simp)) γ)) h‖ ≤ (M + 1) * ‖‖h‖ ^ 2‖
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (by linarith) (sq_nonneg ‖h‖))).mpr fun t => ?_
    let x := γ t
    let y := γ t + h t
    have hx_mem : x ∈ Metric.closedBall (0 : E) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := BoundedContinuousFunction.norm_coe_le_norm γ t
      dsimp [x, R_ball]; linarith
    have hy_mem : y ∈ Metric.closedBall (0 : E) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := BoundedContinuousFunction.norm_coe_le_norm γ t
      have h2 := BoundedContinuousFunction.norm_coe_le_norm h t
      have h3 := norm_add_le (γ t) (h t)
      dsimp [y, R_ball]; linarith
    let g_lin : E → F := fun z => V z - (fderiv ℝ V x) z
    have hg_diff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ g_lin z := fun z _ =>
      hV_diff.differentiableAt.sub (fderiv ℝ V x).differentiableAt
    have hg_fderiv : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g_lin z‖ ≤ M * ‖h‖ := by
      intro z hz
      have hz_mem : z ∈ Metric.closedBall (0 : E) R_ball :=
        (convex_closedBall (0 : E) R_ball).segment_subset hx_mem hy_mem hz
      have hfd : fderiv ℝ g_lin z = fderiv ℝ V z - fderiv ℝ V x :=
        ((hV_diff.differentiableAt.hasFDerivAt).sub (fderiv ℝ V x).hasFDerivAt).fderiv
      rw [hfd]
      have hsub_le : ‖z - x‖ ≤ ‖y - x‖ := by
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        have hzx : a • x + b • y - x = b • (y - x) := by
          calc a • x + b • y - x = (a + b - 1) • x + b • (y - x) := by module
            _ = b • (y - x) := by rw [hab, sub_self, zero_smul, zero_add]
        rw [hzx, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hyx : y - x = h t := by dsimp [x, y]; abel
      calc ‖fderiv ℝ V z - fderiv ℝ V x‖
          ≤ M * ‖z - x‖ := hdf_lip x hx_mem z hz_mem
        _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_left hsub_le hM_nn
        _ = M * ‖h t‖ := by rw [hyx]
        _ ≤ M * ‖h‖ :=
            mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm h t) hM_nn
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fderiv
      (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have hdiff_eq : g_lin y - g_lin x = V (γ t + h t) - V (γ t) - (fderiv ℝ V (γ t)) (h t) := by
      dsimp [g_lin, x, y]; rw [map_add]; abel
    have hyx : y - x = h t := by dsimp [x, y]; abel
    rw [hdiff_eq, hyx] at hmvt
    have hht : ‖h t‖ ≤ ‖h‖ := BoundedContinuousFunction.norm_coe_le_norm h t
    calc ‖((postcompI01 V hV.continuous (γ + h) - postcompI01 V hV.continuous γ -
            (evalPointwiseI01 E F (postcompI01 (fderiv ℝ V)
              (hV.continuous_fderiv (by simp)) γ)) h) t)‖
        = ‖V (γ t + h t) - V (γ t) - (fderiv ℝ V (γ t)) (h t)‖ := rfl
      _ ≤ (M * ‖h‖) * ‖h t‖ := hmvt
      _ ≤ (M * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_left hht (mul_nonneg hM_nn (norm_nonneg h))
      _ = M * ‖h‖ ^ 2 := by ring
      _ ≤ (M + 1) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖h‖)
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : UnitInterval01 →ᵇ E) hc] with h hh
    have hh_lt : ‖h‖ < c := by simpa using hh
    show ‖‖h‖ ^ 2‖ ≤ c * ‖h‖
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)

/-- `postcompI01 V` is `C^m` for every finite `m : ℕ` whenever `V` is `C^∞`. -/
lemma contDiff_nat_postcompI01 {N : ℕ} :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {V : EuclideanSpace ℝ (Fin N) → F} (hV : ContDiff ℝ (⊤ : ℕ∞) V),
      ContDiff ℝ (m : ℕ) (postcompI01 V hV.continuous)
  | 0, F, _, _, V, hV => by
      rw [Nat.cast_zero, contDiff_zero]
      exact (Differentiable.continuous fun γ => (hasFDerivAt_postcompI01 hV γ).differentiableAt)
  | m + 1, F, _, _, V, hV => by
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun γ => (hasFDerivAt_postcompI01 hV γ).differentiableAt, ?_, ?_⟩
      · intro h; simp at h
      · have hfd_eq : fderiv ℝ (postcompI01 V hV.continuous) =
            (evalPointwiseI01 (EuclideanSpace ℝ (Fin N)) F) ∘
              postcompI01 (fderiv ℝ V) (hV.continuous_fderiv (by simp)) := by
          ext γ : 1
          exact (hasFDerivAt_postcompI01 hV γ).fderiv
        rw [hfd_eq]
        have hdf_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ V) :=
          hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        exact (evalPointwiseI01 (EuclideanSpace ℝ (Fin N)) F).contDiff.comp
          (contDiff_nat_postcompI01 m hdf_cd)

/-- `postcompI01 V` is `C^∞` on `UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)` whenever `V` is `C^∞`. -/
lemma contDiff_postcompI01 {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : EuclideanSpace ℝ (Fin N) → F} (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) (postcompI01 V hV.continuous) :=
  contDiff_infty.mpr fun m => contDiff_nat_postcompI01 m hV

/-- Continuous linear Volterra integration operator `(volterra01 u)(t) = ∫_0^t u(τ) dτ` on
`UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)`, satisfying `‖volterra01 u‖ ≤ ‖u‖`. -/
def volterra01 (N : ℕ) :
    (UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)) →L[ℝ]
      (UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t => ∫ τ in (0 : ℝ)..(t : ℝ), u (projIcc 0 1 zero_le_one τ),
           by
             have hc_ext : Continuous (fun τ : ℝ => u (projIcc 0 1 zero_le_one τ)) :=
               u.continuous.comp continuous_projIcc
             have hc_int : Continuous (fun s : ℝ =>
                 ∫ τ in (0 : ℝ)..s, u (projIcc 0 1 zero_le_one τ)) :=
               intervalIntegral.continuous_primitive
                 (fun a b => hc_ext.intervalIntegrable (μ := volume) a b) 0
             exact hc_int.comp continuous_subtype_val⟩
      map_add' := fun u₁ u₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        have hc₁ : Continuous (fun τ : ℝ => u₁ (projIcc 0 1 zero_le_one τ)) :=
          u₁.continuous.comp continuous_projIcc
        have hc₂ : Continuous (fun τ : ℝ => u₂ (projIcc 0 1 zero_le_one τ)) :=
          u₂.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add
          (hc₁.intervalIntegrable (μ := volume) 0 (t : ℝ))
          (hc₂.intervalIntegrable (μ := volume) 0 (t : ℝ))
      map_smul' := fun c u => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact intervalIntegral.integral_smul c (fun τ => u (projIcc 0 1 zero_le_one τ)) }
    1
    (fun u => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun t => ?_
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
        (C := ‖u‖) (f := fun τ => u (projIcc 0 1 zero_le_one τ))
        (fun τ _ => BoundedContinuousFunction.norm_coe_le_norm u _)
      rw [sub_zero, abs_of_nonneg ht0] at h1
      change ‖∫ τ in (0 : ℝ)..(t : ℝ), u (projIcc 0 1 zero_le_one τ)‖ ≤ ‖u‖
      calc ‖∫ τ in (0 : ℝ)..(t : ℝ), u (projIcc 0 1 zero_le_one τ)‖
          ≤ ‖u‖ * (t : ℝ) := h1
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left ht1 (norm_nonneg u)
        _ = ‖u‖ := mul_one _)

lemma norm_volterra01_le {N : ℕ} (u : UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)) :
    ‖volterra01 N u‖ ≤ ‖u‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun t => ?_
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := ‖u‖) (f := fun τ => u (projIcc 0 1 zero_le_one τ))
    (fun τ _ => BoundedContinuousFunction.norm_coe_le_norm u _)
  rw [sub_zero, abs_of_nonneg ht0] at h1
  have heval : (volterra01 N u) t = ∫ τ in (0 : ℝ)..(t : ℝ), u (projIcc 0 1 zero_le_one τ) := rfl
  rw [heval]
  calc ‖∫ τ in (0 : ℝ)..(t : ℝ), u (projIcc 0 1 zero_le_one τ)‖
      ≤ ‖u‖ * (t : ℝ) := h1
    _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left ht1 (norm_nonneg u)
    _ = ‖u‖ := mul_one _

/-- Continuous linear evaluation at `1 ∈ [0, 1]` on `UnitInterval01 →ᵇ E`. -/
def evalOneI01 (N : ℕ) :
    (UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun u => u ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm u ⟨1, ⟨zero_le_one, le_rfl⟩⟩)

/-- Continuous linear embedding of constants `E →L[ℝ] (UnitInterval01 →ᵇ E)`. -/
def constCLMI01 (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] (UnitInterval01 →ᵇ EuclideanSpace ℝ (Fin N)) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.const UnitInterval01 x
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun _ => le_rfl)

/-- **Universal `C^∞` Global Autonomous ODE Flow on `EuclideanSpace ℝ (Fin N)`**:
For every globally `C^∞` vector field `V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)`
with globally bounded derivative `‖fderiv ℝ V x‖ ≤ K` (`K ≥ 0`), there exists a global flow
`flow : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)` that is jointly `C^∞` on
`ℝ × EuclideanSpace ℝ (Fin N)`, satisfies `flow 0 x = x` and `(d/ds)(flow s x) = V(flow s x)`
for all `(s, x)`, and obeys the group law `flow (s₁ + s₂) x = flow s₁ (flow s₂ x)`. -/
theorem exists_global_smooth_ode_flow {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {K : ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hK_nn : 0 ≤ K)
    (hK : ∀ x, ‖fderiv ℝ V x‖ ≤ K) :
    ∃ flow : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin N) => flow p.1 p.2) ∧
      (∀ x, flow 0 x = x) ∧
      (∀ s x, HasDerivAt (fun t => flow t x) (V (flow s x)) s) ∧
      (∀ s₁ s₂ x, flow (s₁ + s₂) x = flow s₁ (flow s₂ x)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let 𝒞 := UnitInterval01 →ᵇ E
  have hV_diff : Differentiable ℝ V := hV.differentiable (by simp)
  have hV_lip_pair : ∀ x y : E, ‖V x - V y‖ ≤ K * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hV_diff.differentiableAt)
      (fun z _ => hK z) convex_univ (mem_univ y) (mem_univ x)
  let K_nn : ℝ≥0 := ⟨K, hK_nn⟩
  have hV_lip : LipschitzWith K_nn V :=
    lipschitzWith_iff_norm_sub_le.mpr hV_lip_pair
  let δ_step : ℝ := 1 / (2 * (K + 1))
  have hδ_pos : 0 < δ_step := by dsimp [δ_step]; positivity
  have h34δ_pos : 0 < 3 / 4 * δ_step := by positivity
  have hδK_lt : (3 / 4 * δ_step) * K ≤ 1 / 2 := by
    have hpos1 : 0 < 2 * (K + 1) := by linarith
    have hpos8 : 0 < 8 * (K + 1) := by linarith
    have hrw : (3 / 4 * δ_step) * K = (3 * K) / (8 * (K + 1)) := by
      dsimp [δ_step]; field_simp [hpos1.ne', hpos8.ne']; ring
    rw [hrw, div_le_div_iff₀ hpos8 (by norm_num : (0 : ℝ) < 2)]
    linarith
  let T_op : ℝ → E → 𝒞 → 𝒞 := fun s x γ =>
    constCLMI01 N x + s • volterra01 N (postcompI01 V hV.continuous γ)
  have hpost_lip : ∀ γ₁ γ₂ : 𝒞,
      ‖postcompI01 V hV.continuous γ₁ - postcompI01 V hV.continuous γ₂‖ ≤ K * ‖γ₁ - γ₂‖ := by
    intro γ₁ γ₂
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hK_nn (norm_nonneg _))).mpr fun t => ?_
    calc ‖V (γ₁ t) - V (γ₂ t)‖
        ≤ K * ‖γ₁ t - γ₂ t‖ := hV_lip_pair (γ₁ t) (γ₂ t)
      _ ≤ K * ‖γ₁ - γ₂‖ :=
          mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (γ₁ - γ₂) t) hK_nn
  have hcontract : ∀ s : ℝ, |s| ≤ 3 / 4 * δ_step → ∀ x : E,
      ContractingWith (1 / 2 : ℝ≥0) (T_op s x) := by
    intro s hs x
    refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.mpr fun γ₁ γ₂ => ?_⟩
    have hdiff : T_op s x γ₁ - T_op s x γ₂ =
        s • volterra01 N (postcompI01 V hV.continuous γ₁ - postcompI01 V hV.continuous γ₂) := by
      refine BoundedContinuousFunction.ext fun t => ?_
      change ((constCLMI01 N x) t + s • (volterra01 N (postcompI01 V hV.continuous γ₁)) t) -
          ((constCLMI01 N x) t + s • (volterra01 N (postcompI01 V hV.continuous γ₂)) t) =
        s • (volterra01 N (postcompI01 V hV.continuous γ₁ - postcompI01 V hV.continuous γ₂)) t
      rw [map_sub]
      simp only [BoundedContinuousFunction.sub_apply]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have h1 := norm_volterra01_le (postcompI01 V hV.continuous γ₁ - postcompI01 V hV.continuous γ₂)
    have h2 := le_trans h1 (hpost_lip γ₁ γ₂)
    have h3 := mul_le_mul hs h2 (norm_nonneg _) (by linarith)
    calc |s| * ‖volterra01 N (postcompI01 V hV.continuous γ₁ - postcompI01 V hV.continuous γ₂)‖
        ≤ (3 / 4 * δ_step) * (K * ‖γ₁ - γ₂‖) := h3
      _ = ((3 / 4 * δ_step) * K) * ‖γ₁ - γ₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖γ₁ - γ₂‖ := mul_le_mul_of_nonneg_right hδK_lt (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖γ₁ - γ₂‖ := by norm_num
  classical
  let Γ_small : ℝ → E → 𝒞 := fun s x =>
    if hs : |s| ≤ 3 / 4 * δ_step then
      ContractingWith.fixedPoint (T_op s x) (hcontract s hs x)
    else constCLMI01 N x
  have hΓ_fp : ∀ s : ℝ, |s| ≤ 3 / 4 * δ_step → ∀ x : E,
      T_op s x (Γ_small s x) = Γ_small s x := by
    intro s hs x
    have hdef : Γ_small s x = ContractingWith.fixedPoint (T_op s x) (hcontract s hs x) :=
      dite_eq_left_of_eq_true (eq_true hs)
    rw [hdef]
    exact (hcontract s hs x).fixedPoint_isFixedPt
  have hΓ_uniq : ∀ s : ℝ, |s| ≤ 3 / 4 * δ_step → ∀ x : E, ∀ γ : 𝒞,
      T_op s x γ = γ → γ = Γ_small s x := by
    intro s hs x γ hfp
    have hdef : Γ_small s x = ContractingWith.fixedPoint (T_op s x) (hcontract s hs x) :=
      dite_eq_left_of_eq_true (eq_true hs)
    rw [hdef]
    exact (hcontract s hs x).fixedPoint_unique hfp
  let flow_small : ℝ → E → E := fun s x => evalOneI01 N (Γ_small s x)
  have hflow_small_zero : ∀ x : E, flow_small 0 x = x := by
    intro x
    have h0 : |(0 : ℝ)| ≤ 3 / 4 * δ_step := by rw [abs_zero]; exact h34δ_pos.le
    have hfp0 : T_op 0 x (constCLMI01 N x) = constCLMI01 N x := by
      refine BoundedContinuousFunction.ext fun t => ?_
      change (constCLMI01 N x) t + (0 : ℝ) • (volterra01 N (postcompI01 V hV.continuous (constCLMI01 N x))) t =
        (constCLMI01 N x) t
      rw [zero_smul, add_zero]
    have heq := hΓ_uniq 0 h0 x (constCLMI01 N x) hfp0
    dsimp [flow_small]
    rw [← heq]
    rfl
  let Φ_ode : (ℝ × E) × 𝒞 → 𝒞 := fun u =>
    u.2 - constCLMI01 N u.1.2 - u.1.1 • volterra01 N (postcompI01 V hV.continuous u.2)
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ_ode := by
    refine (contDiff_snd.sub ((constCLMI01 N).contDiff.comp (contDiff_snd.comp contDiff_fst))).sub ?_
    exact (contDiff_fst.comp contDiff_fst).smul
      ((volterra01 N).contDiff.comp ((contDiff_postcompI01 hV).comp contDiff_snd))
  have hflow_small_cd : ∀ s₀ : ℝ, |s₀| < 3 / 4 * δ_step → ∀ x₀ : E,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow_small p.1 p.2) (s₀, x₀) := by
    intro s₀ hs₀ x₀
    let γ₀ := Γ_small s₀ x₀
    let u₀ : (ℝ × E) × 𝒞 := ((s₀, x₀), γ₀)
    have hΦ_u₀ : Φ_ode u₀ = 0 := by
      have h1 := hΓ_fp s₀ hs₀.le x₀
      change γ₀ - constCLMI01 N x₀ - s₀ • volterra01 N (postcompI01 V hV.continuous γ₀) = 0
      calc γ₀ - constCLMI01 N x₀ - s₀ • volterra01 N (postcompI01 V hV.continuous γ₀)
          = γ₀ - T_op s₀ x₀ γ₀ := by dsimp [T_op]; abel
        _ = 0 := by rw [h1, sub_self]
    let B : 𝒞 →L[ℝ] 𝒞 :=
      s₀ • ((volterra01 N).comp
        (evalPointwiseI01 E E (postcompI01 (fderiv ℝ V) (hV.continuous_fderiv (by simp)) γ₀)))
    have hB_norm : ‖B‖ < 1 := by
      have hle : ‖B‖ ≤ |s₀| * K := by
        refine ContinuousLinearMap.opNorm_le_bound B (mul_nonneg (abs_nonneg s₀) hK_nn) fun h => ?_
        have hBh : B h = s₀ • volterra01 N
            ((evalPointwiseI01 E E (postcompI01 (fderiv ℝ V)
              (hV.continuous_fderiv (by simp)) γ₀)) h) := rfl
        rw [hBh, norm_smul, Real.norm_eq_abs]
        have hv1 := norm_volterra01_le
          ((evalPointwiseI01 E E (postcompI01 (fderiv ℝ V) (hV.continuous_fderiv (by simp)) γ₀)) h)
        have hv2 : ‖(evalPointwiseI01 E E
            (postcompI01 (fderiv ℝ V) (hV.continuous_fderiv (by simp)) γ₀)) h‖ ≤ K * ‖h‖ := by
          refine (BoundedContinuousFunction.norm_le (mul_nonneg hK_nn (norm_nonneg h))).mpr fun t => ?_
          have heval_pt : (((evalPointwiseI01 E E) (postcompI01 (fderiv ℝ V)
              (hV.continuous_fderiv (by simp)) γ₀)) h) t = (fderiv ℝ V (γ₀ t)) (h t) := rfl
          rw [heval_pt]
          calc ‖(fderiv ℝ V (γ₀ t)) (h t)‖
              ≤ ‖fderiv ℝ V (γ₀ t)‖ * ‖h t‖ := (fderiv ℝ V (γ₀ t)).le_opNorm (h t)
            _ ≤ K * ‖h‖ :=
                mul_le_mul (hK (γ₀ t)) (BoundedContinuousFunction.norm_coe_le_norm h t)
                  (norm_nonneg _) hK_nn
        calc |s₀| * ‖volterra01 N ((evalPointwiseI01 E E _) h)‖
            ≤ |s₀| * (K * ‖h‖) := mul_le_mul_of_nonneg_left (le_trans hv1 hv2) (abs_nonneg s₀)
          _ = (|s₀| * K) * ‖h‖ := by ring
      have hlt_half : |s₀| * K ≤ 1 / 2 :=
        le_trans (mul_le_mul_of_nonneg_right hs₀.le hK_nn) hδK_lt
      linarith
    have hfd_inr : fderiv ℝ Φ_ode u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × E) 𝒞 =
        ContinuousLinearMap.id ℝ 𝒞 - B := by
      have hslice_d1 : HasFDerivAt (fun γ : 𝒞 => Φ_ode ((s₀, x₀), γ))
          (fderiv ℝ Φ_ode u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × E) 𝒞) γ₀ := by
        have hinr : HasFDerivAt (fun γ : 𝒞 => ((s₀, x₀), γ))
            (ContinuousLinearMap.inr ℝ (ℝ × E) 𝒞) γ₀ :=
          (hasFDerivAt_const (s₀, x₀) γ₀).prodMk (hasFDerivAt_id γ₀)
        exact ((hΦ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp γ₀ hinr
      have hslice_d2 : HasFDerivAt (fun γ : 𝒞 => Φ_ode ((s₀, x₀), γ))
          (ContinuousLinearMap.id ℝ 𝒞 - B) γ₀ := by
        have h1 : HasFDerivAt (fun γ : 𝒞 => γ - constCLMI01 N x₀)
            (ContinuousLinearMap.id ℝ 𝒞) γ₀ :=
          (hasFDerivAt_id γ₀).sub_const (constCLMI01 N x₀)
        have h2 : HasFDerivAt
            (fun γ : 𝒞 => s₀ • volterra01 N (postcompI01 V hV.continuous γ)) B γ₀ := by
          have hp : HasFDerivAt (fun γ : 𝒞 => volterra01 N (postcompI01 V hV.continuous γ))
              ((volterra01 N).comp (evalPointwiseI01 E E
                (postcompI01 (fderiv ℝ V) (hV.continuous_fderiv (by simp)) γ₀))) γ₀ :=
            (volterra01 N).hasFDerivAt.comp γ₀ (hasFDerivAt_postcompI01 hV γ₀)
          exact hp.const_smul s₀
        exact h1.sub h2
      exact hslice_d1.unique hslice_d2
    have hinv : (fderiv ℝ Φ_ode u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × E) 𝒞).IsInvertible := by
      rw [hfd_inr]
      let u_unit : (𝒞 →L[ℝ] 𝒞)ˣ := Units.oneSub B hB_norm
      let e_equiv : 𝒞 ≃L[ℝ] 𝒞 :=
        { toLinearEquiv :=
            { toLinearMap := (u_unit.val : 𝒞 →ₗ[ℝ] 𝒞)
              invFun := u_unit.inv
              left_inv := fun γ => congrArg (fun T : 𝒞 →L[ℝ] 𝒞 => T γ) u_unit.inv_mul
              right_inv := fun γ => congrArg (fun T : 𝒞 →L[ℝ] 𝒞 => T γ) u_unit.mul_inv }
          continuous_toFun := u_unit.val.continuous
          continuous_invFun := u_unit.inv.continuous }
      exact ⟨e_equiv, rfl⟩
    have hcdf : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) Φ_ode u₀ := hΦ_cd.contDiffAt
    have hpn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
    let ψ := hcdf.implicitFunction hpn hinv
    have hψ_cd : ContDiffAt ℝ (⊤ : ℕ∞) ψ (s₀, x₀) :=
      hcdf.contDiffAt_implicitFunction hpn hinv
    have hev_eq : (fun p : ℝ × E => Γ_small p.1 p.2) =ᶠ[nhds (s₀, x₀)] ψ := by
      have hopen : IsOpen {p : ℝ × E | |p.1| < 3 / 4 * δ_step} :=
        isOpen_lt continuous_fst.abs continuous_const
      filter_upwards [hcdf.eventually_apply_implicitFunction hpn hinv,
        hopen.mem_nhds hs₀] with p hp_eq hp_lt
      rw [hΦ_u₀] at hp_eq
      have hfp_p : T_op p.1 p.2 (ψ p) = ψ p := by
        have h1 : ψ p - T_op p.1 p.2 (ψ p) = 0 := by
          calc ψ p - T_op p.1 p.2 (ψ p)
              = Φ_ode (p, ψ p) := by dsimp [Φ_ode, T_op]; abel
            _ = 0 := hp_eq
        exact (sub_eq_zero.mp h1).symm
      exact (hΓ_uniq p.1 hp_lt.le p.2 (ψ p) hfp_p).symm
    have hΓ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × E => Γ_small p.1 p.2) (s₀, x₀) :=
      hψ_cd.congr_of_eventuallyEq hev_eq
    exact (evalOneI01 N).contDiff.contDiffAt.comp (s₀, x₀) hΓ_cd
  have hflow_scale : ∀ s : ℝ, |s| ≤ 3 / 4 * δ_step → ∀ x : E, ∀ τ : UnitInterval01,
      flow_small (s * (τ : ℝ)) x = Γ_small s x τ := by
    intro s hs x τ
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : (τ : ℝ) ≤ 1 := τ.2.2
    have hsτ : |s * (τ : ℝ)| ≤ 3 / 4 * δ_step := by
      rw [abs_mul, abs_of_nonneg hτ0]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg s) hτ1) hs
    let γ := Γ_small s x
    have hmul_le1 : ∀ a b : ℝ, 0 ≤ b → a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b hb ha hb1 =>
      le_trans (mul_le_of_le_one_left hb ha) hb1
    let mulτ : UnitInterval01 → UnitInterval01 := fun t =>
      ⟨(τ : ℝ) * (t : ℝ), ⟨mul_nonneg hτ0 t.2.1, hmul_le1 (τ : ℝ) (t : ℝ) t.2.1 hτ1 t.2.2⟩⟩
    have hmulτ_cont : Continuous mulτ :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let γ_τ : 𝒞 := BoundedContinuousFunction.mkOfCompact
      ⟨fun t => γ (mulτ t), γ.continuous.comp hmulτ_cont⟩
    have hfp_τ : T_op (s * (τ : ℝ)) x γ_τ = γ_τ := by
      have hγ_eq : T_op s x γ = γ := hΓ_fp s hs x
      let F₁ : ℝ → E := fun u =>
        x + ∫ w in (0 : ℝ)..((τ : ℝ) * u), s • V (γ (projIcc 0 1 zero_le_one w))
      let F₂ : ℝ → E := fun u =>
        x + (s * (τ : ℝ)) • ∫ v in (0 : ℝ)..u, V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * v)))
      have hc1 : Continuous (fun w : ℝ => s • V (γ (projIcc 0 1 zero_le_one w))) :=
        (continuous_const (y := s)).smul (hV.continuous.comp (γ.continuous.comp continuous_projIcc))
      have hc2 : Continuous (fun v : ℝ => V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * v)))) :=
        hV.continuous.comp (γ.continuous.comp
          (continuous_projIcc.comp ((continuous_const (y := (τ : ℝ))).mul continuous_id)))
      have hdF₁ : ∀ u : ℝ, HasDerivAt F₁
          ((τ : ℝ) • (s • V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * u))))) u := by
        intro u
        have hint := intervalIntegral.integral_hasDerivAt_right
          (hc1.intervalIntegrable (μ := volume) 0 ((τ : ℝ) * u))
          (hc1.stronglyMeasurableAtFilter volume (nhds ((τ : ℝ) * u)))
          hc1.continuousAt
        have hf_mul : HasDerivAt (fun r : ℝ => (τ : ℝ) * r) (τ : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (τ : ℝ)
        have hcomp : HasDerivAt
            (fun r => ∫ w in (0 : ℝ)..((τ : ℝ) * r), s • V (γ (projIcc 0 1 zero_le_one w)))
            ((τ : ℝ) • (s • V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * u))))) u :=
          hint.scomp u hf_mul
        exact hcomp.const_add x
      have hdF₂ : ∀ u : ℝ, HasDerivAt F₂
          ((s * (τ : ℝ)) • V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * u)))) u := by
        intro u
        have hint := intervalIntegral.integral_hasDerivAt_right
          (hc2.intervalIntegrable (μ := volume) 0 u)
          (hc2.stronglyMeasurableAtFilter volume (nhds u))
          hc2.continuousAt
        have hsm : HasDerivAt
            (fun r => (s * (τ : ℝ)) • ∫ v in (0 : ℝ)..r, V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * v))))
            ((s * (τ : ℝ)) • V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * u)))) u :=
          hint.const_smul (s * (τ : ℝ))
        exact hsm.const_add x
      have hdiff_zero : ∀ u : ℝ, HasDerivAt (fun r => F₂ r - F₁ r) 0 u := by
        intro u
        convert (hdF₂ u).sub (hdF₁ u) using 1
        rw [smul_smul, mul_comm (τ : ℝ) s, sub_self]
      have hconst := is_const_of_deriv_eq_zero (fun u => (hdiff_zero u).differentiableAt)
        (fun u => (hdiff_zero u).deriv)
      refine BoundedContinuousFunction.ext fun t => ?_
      have h0 : F₂ 0 - F₁ 0 = 0 := by simp [F₁, F₂]
      have ht_eq : F₂ (t : ℝ) = F₁ (t : ℝ) := sub_eq_zero.mp ((hconst (t : ℝ) 0).trans h0)
      have hproj_mul : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
          projIcc 0 1 zero_le_one ((τ : ℝ) * v) = ⟨(τ : ℝ) * v,
            ⟨mul_nonneg hτ0 hv.1, hmul_le1 (τ : ℝ) v hv.1 hτ1 hv.2⟩⟩ := by
        intro v hv
        exact projIcc_of_mem zero_le_one ⟨mul_nonneg hτ0 hv.1, hmul_le1 (τ : ℝ) v hv.1 hτ1 hv.2⟩
      have hF₂_eq : F₂ (t : ℝ) = (T_op (s * (τ : ℝ)) x γ_τ) t := by
        change x + (s * (τ : ℝ)) • ∫ v in (0 : ℝ)..(t : ℝ),
            V (γ (projIcc 0 1 zero_le_one ((τ : ℝ) * v))) =
          x + (s * (τ : ℝ)) • ∫ v in (0 : ℝ)..(t : ℝ),
            V (γ (mulτ (projIcc 0 1 zero_le_one v)))
        congr 2
        refine intervalIntegral.integral_congr fun v hv => ?_
        have hv' : v ∈ Icc (0 : ℝ) 1 := by
          rw [uIcc_of_le t.2.1] at hv
          exact ⟨hv.1, le_trans hv.2 t.2.2⟩
        have hp1 : (projIcc 0 1 zero_le_one v : ℝ) = v :=
          congrArg Subtype.val (projIcc_of_mem zero_le_one hv')
        congr 2
        exact (hproj_mul v hv').trans (Subtype.ext (by simp [mulτ, hp1]))
      have hF₁_eq : F₁ (t : ℝ) = γ_τ t := by
        have hγ_t : (T_op s x γ) (mulτ t) = γ (mulτ t) :=
          congrArg (fun f : 𝒞 => f (mulτ t)) hγ_eq
        have hγ_eval : (T_op s x γ) (mulτ t) =
            x + s • ∫ w in (0 : ℝ)..((τ : ℝ) * (t : ℝ)),
              V (γ (projIcc 0 1 zero_le_one w)) := rfl
        have hγτ_eval : γ_τ t = γ (mulτ t) := rfl
        rw [hγτ_eval, ← hγ_t, hγ_eval]
        dsimp [F₁]
        rw [← intervalIntegral.integral_smul]
      rw [← hF₂_eq, ht_eq, hF₁_eq]
    have heq := hΓ_uniq (s * (τ : ℝ)) hsτ x γ_τ hfp_τ
    dsimp [flow_small]
    rw [← heq]
    change γ (mulτ ⟨1, ⟨zero_le_one, le_rfl⟩⟩) = γ τ
    congr 1
    exact Subtype.ext (mul_one (τ : ℝ))
  have hflow_small_deriv : ∀ u : ℝ, |u| < 3 / 4 * δ_step → ∀ x : E,
      HasDerivAt (fun t => flow_small t x) (V (flow_small u x)) u := by
    intro u hu x
    have hne_case : ∀ w : ℝ, |w| < 3 / 4 * δ_step → w ≠ 0 →
        HasDerivAt (fun t => flow_small t x) (V (flow_small w x)) w := by
      intro w hw hw0
      let s₁ : ℝ := if 0 < w then (w + 3 / 4 * δ_step) / 2 else (w - 3 / 4 * δ_step) / 2
      have hs₁_ne : s₁ ≠ 0 := by
        by_cases hpos : 0 < w
        · have hdef : s₁ = (w + 3 / 4 * δ_step) / 2 := by simp [s₁, hpos]
          rw [hdef]; linarith
        · have hneg : w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw0
          have hdef : s₁ = (w - 3 / 4 * δ_step) / 2 := by simp [s₁, hpos]
          rw [hdef]; linarith
      have hs₁_le : |s₁| ≤ 3 / 4 * δ_step := by
        rw [abs_lt] at hw
        by_cases hpos : 0 < w
        · have hdef : s₁ = (w + 3 / 4 * δ_step) / 2 := by simp [s₁, hpos]
          rw [hdef, abs_of_pos (by linarith)]; linarith
        · have hneg : w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw0
          have hdef : s₁ = (w - 3 / 4 * δ_step) / 2 := by simp [s₁, hpos]
          rw [hdef, abs_of_neg (by linarith)]; linarith
      have hratio_Ioo : w / s₁ ∈ Ioo (0 : ℝ) 1 := by
        rw [abs_lt] at hw
        by_cases hpos : 0 < w
        · have hdef : s₁ = (w + 3 / 4 * δ_step) / 2 := by simp [s₁, hpos]
          rw [hdef]
          have hs₁_pos : 0 < (w + 3 / 4 * δ_step) / 2 := by linarith
          exact ⟨div_pos hpos hs₁_pos, (div_lt_one hs₁_pos).mpr (by linarith)⟩
        · have hneg : w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw0
          have hdef : s₁ = (w - 3 / 4 * δ_step) / 2 := by simp [s₁, hpos]
          rw [hdef]
          have hs₁_neg : (w - 3 / 4 * δ_step) / 2 < 0 := by linarith
          refine ⟨div_pos_of_neg_of_neg hneg hs₁_neg, ?_⟩
          rw [div_lt_iff_of_neg hs₁_neg]; linarith
      let γ₁ := Γ_small s₁ x
      have hc1 : Continuous (fun v : ℝ => s₁ • V (γ₁ (projIcc 0 1 zero_le_one v))) :=
        (continuous_const (y := s₁)).smul (hV.continuous.comp (γ₁.continuous.comp continuous_projIcc))
      let G : ℝ → E := fun t =>
        x + ∫ v in (0 : ℝ)..(t / s₁), s₁ • V (γ₁ (projIcc 0 1 zero_le_one v))
      have hev_G : (fun t => flow_small t x) =ᶠ[nhds w] G := by
        have hopen : IsOpen {t : ℝ | t / s₁ ∈ Ioo (0 : ℝ) 1} :=
          isOpen_Ioo.preimage (continuous_id.div_const s₁)
        filter_upwards [hopen.mem_nhds hratio_Ioo] with t ht
        have ht_eq : t = s₁ * (t / s₁) := by field_simp [hs₁_ne]
        let τ_t : UnitInterval01 := ⟨t / s₁, ⟨ht.1.le, ht.2.le⟩⟩
        have hsc := hflow_scale s₁ hs₁_le x τ_t
        have h1 : s₁ * (τ_t : ℝ) = t := ht_eq.symm
        rw [h1] at hsc
        rw [hsc]
        have hfp1 := congrArg (fun f : 𝒞 => f τ_t) (hΓ_fp s₁ hs₁_le x)
        have hfp_eval : (T_op s₁ x γ₁) τ_t =
            x + s₁ • ∫ v in (0 : ℝ)..(t / s₁), V (γ₁ (projIcc 0 1 zero_le_one v)) := rfl
        rw [← hfp1, hfp_eval]
        dsimp [G]
        rw [← intervalIntegral.integral_smul]
      have hdG : HasDerivAt G (V (flow_small w x)) w := by
        let F_int : ℝ → E := fun u =>
          ∫ v in (0 : ℝ)..u, s₁ • V (γ₁ (projIcc 0 1 zero_le_one v))
        have hint : HasDerivAt F_int
            (s₁ • V (γ₁ (projIcc 0 1 zero_le_one (w / s₁)))) (w / s₁) :=
          intervalIntegral.integral_hasDerivAt_right
            (hc1.intervalIntegrable (μ := volume) 0 (w / s₁))
            (hc1.stronglyMeasurableAtFilter volume (nhds (w / s₁)))
            hc1.continuousAt
        have hf_div : HasDerivAt (fun t : ℝ => t / s₁) (1 / s₁) w := by
          simpa using (hasDerivAt_id w).div_const s₁
        have hcomp : HasDerivAt (F_int ∘ fun t : ℝ => t / s₁)
            ((1 / s₁) • (s₁ • V (γ₁ (projIcc 0 1 zero_le_one (w / s₁))))) w :=
          hint.scomp w hf_div
        have hd_add : HasDerivAt G
            ((1 / s₁) • (s₁ • V (γ₁ (projIcc 0 1 zero_le_one (w / s₁))))) w :=
          hcomp.const_add x
        convert hd_add using 1
        rw [one_div, smul_smul, inv_mul_cancel₀ hs₁_ne, one_smul]
        let τ_w : UnitInterval01 := ⟨w / s₁, ⟨hratio_Ioo.1.le, hratio_Ioo.2.le⟩⟩
        have hproj : projIcc 0 1 zero_le_one (w / s₁) = τ_w :=
          projIcc_of_mem zero_le_one ⟨hratio_Ioo.1.le, hratio_Ioo.2.le⟩
        rw [hproj]
        have hsc := hflow_scale s₁ hs₁_le x τ_w
        have hw_eq : s₁ * (τ_w : ℝ) = w := by dsimp [τ_w]; field_simp [hs₁_ne]
        rw [hw_eq] at hsc
        rw [hsc]
      exact hdG.congr_of_eventuallyEq hev_G
    by_cases hu0 : u = 0
    · subst hu0
      have hcd_t : ∀ t : ℝ, |t| < 3 / 4 * δ_step →
          ContDiffAt ℝ (⊤ : ℕ∞) (fun r => flow_small r x) t := by
        intro t ht
        have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => (r, x)) t :=
          contDiffAt_id.prodMk (contDiffAt_const (c := x))
        exact ContDiffAt.comp (g := fun p : ℝ × E => flow_small p.1 p.2) t
          (hflow_small_cd t ht x) hpair
      have hdiff0 : DifferentiableAt ℝ (fun r => flow_small r x) 0 :=
        (hcd_t 0 (by rw [abs_zero]; exact h34δ_pos)).differentiableAt (by simp)
      have hderiv_cont : ContinuousAt (deriv fun r => flow_small r x) 0 := by
        have hcd1 : ContDiffAt ℝ 1 (fun r => flow_small r x) 0 :=
          (hcd_t 0 (by rw [abs_zero]; exact h34δ_pos)).of_le (by simp)
        obtain ⟨U_nhds, hU_mem, hU_cd⟩ := hcd1.contDiffOn (m := 1) le_rfl (by simp)
        obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
        have hopen_ball := Metric.isOpen_ball (x := (0 : ℝ)) (ε := r₀)
        have hcd_ball : ContDiffOn ℝ 1 (fun r => flow_small r x) (Metric.ball 0 r₀) :=
          hU_cd.mono hr₀_sub
        exact (hcd_ball.continuousOn_deriv_of_isOpen hopen_ball le_rfl).continuousAt
          (Metric.ball_mem_nhds 0 hr₀_pos)
      have hV_cont : ContinuousAt (fun r => V (flow_small r x)) 0 :=
        hV.continuous.continuousAt.comp hdiff0.continuousAt
      have hev_d : (deriv fun r => flow_small r x) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
          (fun r => V (flow_small r x)) := by
        have hopen : IsOpen {r : ℝ | |r| < 3 / 4 * δ_step} :=
          isOpen_lt continuous_id.abs continuous_const
        have h0_in : (0 : ℝ) ∈ {r : ℝ | |r| < 3 / 4 * δ_step} := by
          change |(0 : ℝ)| < 3 / 4 * δ_step; rw [abs_zero]; exact h34δ_pos
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0_in),
          self_mem_nhdsWithin] with r hr hne
        exact (hne_case r hr hne).deriv
      have hlim1 : Tendsto (deriv fun r => flow_small r x) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (deriv (fun r => flow_small r x) 0)) :=
        hderiv_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (deriv fun r => flow_small r x) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (V (flow_small 0 x))) :=
        (hV_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_d.symm
      have hderiv0 : deriv (fun r => flow_small r x) 0 = V (flow_small 0 x) :=
        tendsto_nhds_unique hlim1 hlim2
      rw [← hderiv0]
      exact hdiff0.hasDerivAt
    · exact hne_case u hu hu0
  have hflow_small_add : ∀ s₁ s₂ : ℝ,
      |s₁| < 3 / 4 * δ_step → |s₂| < 3 / 4 * δ_step → |s₁ + s₂| < 3 / 4 * δ_step →
      ∀ x : E, flow_small (s₁ + s₂) x = flow_small s₁ (flow_small s₂ x) := by
    intro s₁ s₂ hs₁ hs₂ hs₁₂ x
    let a_l := max (-(3 / 4 * δ_step)) (-(3 / 4 * δ_step) - s₂)
    let b_r := min (3 / 4 * δ_step) (3 / 4 * δ_step - s₂)
    have h0_mem : (0 : ℝ) ∈ Ioo a_l b_r := by
      rw [abs_lt] at hs₂
      dsimp [a_l, b_r]
      exact ⟨max_lt (by linarith) (by linarith), lt_min h34δ_pos (by linarith)⟩
    have hs₁_mem : s₁ ∈ Ioo a_l b_r := by
      rw [abs_lt] at hs₁ hs₁₂
      dsimp [a_l, b_r]
      exact ⟨max_lt hs₁.1 (by linarith), lt_min hs₁.2 (by linarith)⟩
    have heq := ODE_solution_unique_of_mem_Ioo
      (v := fun _ : ℝ => V) (s := fun _ : ℝ => (univ : Set E)) (K := K_nn)
      (f := fun t => flow_small (t + s₂) x)
      (g := fun t => flow_small t (flow_small s₂ x))
      (fun _ _ => hV_lip.lipschitzOnWith)
      h0_mem
      (fun t ht => by
        have ht1 := max_lt_iff.mp ht.1
        have ht2 := lt_min_iff.mp ht.2
        have ht_lt : |t + s₂| < 3 / 4 * δ_step := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hflow_small_deriv (t + s₂) ht_lt x).comp_add_const t s₂, trivial⟩)
      (fun t ht => by
        have ht1 := max_lt_iff.mp ht.1
        have ht2 := lt_min_iff.mp ht.2
        have ht_lt : |t| < 3 / 4 * δ_step := abs_lt.mpr ⟨ht1.1, ht2.1⟩
        exact ⟨hflow_small_deriv t ht_lt (flow_small s₂ x), trivial⟩)
      (by simp [hflow_small_zero])
    exact heq hs₁_mem
  have hiter_small : ∀ (m : ℕ), 1 ≤ m → ∀ s : ℝ, |s| < 3 / 4 * δ_step → ∀ x : E,
      ((flow_small (s / (m : ℝ)))^[m]) x = flow_small s x := by
    intro m hm s hs x
    have hk_step : ∀ k ≤ m, ((flow_small (s / (m : ℝ)))^[k]) x =
        flow_small ((k : ℝ) * (s / (m : ℝ))) x := by
      intro k hk
      induction k with
      | zero => simp [hflow_small_zero]
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih (by omega)]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have h1 : |s / (m : ℝ)| < 3 / 4 * δ_step := by
            rw [abs_div, abs_of_pos hm_pos]
            exact lt_of_le_of_lt (div_le_self (abs_nonneg s) (by exact_mod_cast hm)) hs
          have h2 : |(k : ℝ) * (s / (m : ℝ))| < 3 / 4 * δ_step := by
            rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hm_pos,
                mul_div_left_comm]
            have hkm : (k : ℝ) / (m : ℝ) ≤ 1 :=
              (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : k ≤ m))
            exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s) hkm) hs
          have h3 : |s / (m : ℝ) + (k : ℝ) * (s / (m : ℝ))| < 3 / 4 * δ_step := by
            have hrw : s / (m : ℝ) + (k : ℝ) * (s / (m : ℝ)) =
                (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * s := by push_cast; ring
            rw [hrw, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)]
            have hkm : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
              (div_le_one hm_pos).mpr (by exact_mod_cast hk)
            exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) hkm) hs
          rw [← hflow_small_add (s / (m : ℝ)) ((k : ℝ) * (s / (m : ℝ))) h1 h2 h3 x]
          congr 1; push_cast; ring
    have hfin := hk_step m le_rfl
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rwa [mul_div_cancel₀ _ hm_ne] at hfin
  have hiter_comm : ∀ (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → ∀ s : ℝ,
      |s / (m₁ : ℝ)| < 3 / 4 * δ_step → |s / (m₂ : ℝ)| < 3 / 4 * δ_step → ∀ x : E,
      ((flow_small (s / (m₁ : ℝ)))^[m₁]) x = ((flow_small (s / (m₂ : ℝ)))^[m₂]) x := by
    intro m₁ m₂ hm₁ hm₂ s h1 h2 x
    have hprod_eq : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → |s / (a : ℝ)| < 3 / 4 * δ_step →
        ((flow_small (s / ((a * b : ℕ) : ℝ)))^[a * b]) x = ((flow_small (s / (a : ℝ)))^[a]) x := by
      intro a b ha hb hsa
      have hfun_eq : (flow_small (s / ((a * b : ℕ) : ℝ)))^[b] = flow_small (s / (a : ℝ)) := by
        funext z
        have hrw : s / ((a * b : ℕ) : ℝ) = (s / (a : ℝ)) / (b : ℝ) := by
          push_cast; rw [div_div]
        rw [hrw]
        exact hiter_small b hb (s / (a : ℝ)) hsa z
      calc ((flow_small (s / ((a * b : ℕ) : ℝ)))^[a * b]) x
          = ((flow_small (s / ((a * b : ℕ) : ℝ)))^[b * a]) x := by
              exact congrFun (congrArg (fun k => (flow_small (s / ((a * b : ℕ) : ℝ)))^[k]) (mul_comm a b)) x
        _ = (((flow_small (s / ((a * b : ℕ) : ℝ)))^[b])^[a]) x := by rw [Function.iterate_mul]
        _ = ((flow_small (s / (a : ℝ)))^[a]) x := by rw [hfun_eq]
    rw [← hprod_eq m₁ m₂ hm₁ hm₂ h1, mul_comm m₁ m₂, hprod_eq m₂ m₁ hm₂ hm₁ h2]
  let stepCount : ℝ → ℕ := fun s => Nat.floor (|s| / (δ_step / 2)) + 1
  have hstep_ge1 : ∀ s : ℝ, 1 ≤ stepCount s := fun s => Nat.succ_le_succ (Nat.zero_le _)
  have hstep_lt : ∀ s : ℝ, |s / (stepCount s : ℝ)| < 3 / 4 * δ_step := by
    intro s
    have hpos : (0 : ℝ) < (stepCount s : ℝ) := by exact_mod_cast (Nat.succ_pos _)
    have hgt : |s| / (δ_step / 2) < (stepCount s : ℝ) := by
      dsimp [stepCount]; push_cast
      exact Nat.lt_floor_add_one _
    have hdiv : |s| / (stepCount s : ℝ) ≤ δ_step / 2 := by
      rw [div_le_iff₀ hpos]
      have h1 := (div_lt_iff₀ (by positivity : 0 < δ_step / 2)).mp hgt
      linarith
    rw [abs_div, abs_of_pos hpos]
    linarith
  let flow : ℝ → E → E := fun s x => ((flow_small (s / (stepCount s : ℝ)))^[stepCount s]) x
  have hflow_eq_fixed : ∀ (m : ℕ), 1 ≤ m → ∀ s : ℝ, |s / (m : ℝ)| < 3 / 4 * δ_step → ∀ x : E,
      flow s x = ((flow_small (s / (m : ℝ)))^[m]) x :=
    fun m hm s hs x => hiter_comm (stepCount s) m (hstep_ge1 s) hm s (hstep_lt s) hs x
  have hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s₀, x₀⟩
    let m : ℕ := stepCount s₀
    have hm1 : 1 ≤ m := hstep_ge1 s₀
    have hs₀_lt : |s₀ / (m : ℝ)| < 3 / 4 * δ_step := hstep_lt s₀
    let U_m : Set (ℝ × E) := {p : ℝ × E | |p.1 / (m : ℝ)| < 3 / 4 * δ_step}
    have hU_open : IsOpen U_m :=
      isOpen_lt ((continuous_fst.div_const (m : ℝ)).abs) continuous_const
    have hiter_cd : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × E => ((flow_small (p.1 / (m : ℝ)))^[k]) p.2) U_m := by
      intro k
      induction k with
      | zero => exact contDiffOn_snd
      | succ k ih =>
          have hpair : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun p : ℝ × E => (p.1 / (m : ℝ), ((flow_small (p.1 / (m : ℝ)))^[k]) p.2)) U_m :=
            (contDiffOn_fst.div_const (m : ℝ)).prodMk ih
          intro p hp
          rw [show (fun q : ℝ × E => ((flow_small (q.1 / (m : ℝ)))^[k + 1]) q.2) =
              (fun r : ℝ × E => flow_small r.1 r.2) ∘
                (fun q : ℝ × E => (q.1 / (m : ℝ), ((flow_small (q.1 / (m : ℝ)))^[k]) q.2)) by
              ext q; simp [Function.iterate_succ_apply']]
          exact (ContDiffAt.comp (g := fun r : ℝ × E => flow_small r.1 r.2) p
            (hflow_small_cd (p.1 / (m : ℝ)) hp _)
            (hpair.contDiffAt (hU_open.mem_nhds hp))).contDiffWithinAt
    have hev : (fun p : ℝ × E => flow p.1 p.2) =ᶠ[nhds (s₀, x₀)]
        (fun p : ℝ × E => ((flow_small (p.1 / (m : ℝ)))^[m]) p.2) := by
      filter_upwards [hU_open.mem_nhds hs₀_lt] with p hp
      exact hflow_eq_fixed m hm1 p.1 hp p.2
    exact ((hiter_cd m).contDiffAt (hU_open.mem_nhds hs₀_lt)).congr_of_eventuallyEq hev
  have hflow_zero : ∀ x : E, flow 0 x = x := by
    intro x
    rw [hflow_eq_fixed 1 le_rfl 0 (by rw [zero_div, abs_zero]; exact h34δ_pos) x]
    simp [hflow_small_zero]
  have hflow_deriv : ∀ s : ℝ, ∀ x : E, HasDerivAt (fun t => flow t x) (V (flow s x)) s := by
    intro s x
    let m : ℕ := Nat.floor (|s| / (δ_step / 4)) + 2
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hs_div : |s / (m : ℝ)| < δ_step / 2 := by
      have hgt : |s| / (δ_step / 4) < (m : ℝ) := by
        dsimp [m]; push_cast
        linarith [Nat.lt_floor_add_one (|s| / (δ_step / 4))]
      have h1 : |s| / (m : ℝ) < δ_step / 4 := by
        rw [div_lt_iff₀ hm_pos]
        have h2 := (div_lt_iff₀ (by positivity : 0 < δ_step / 4)).mp hgt
        linarith
      rw [abs_div, abs_of_pos hm_pos]
      linarith
    have hev_shift : (fun t => flow t x) =ᶠ[nhds s]
        (fun t => flow_small (t - s) (flow s x)) := by
      have hopen : IsOpen {t : ℝ | |t - s| < δ_step / 4} :=
        isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
      have hs_in : s ∈ {t : ℝ | |t - s| < δ_step / 4} := by
        change |s - s| < δ_step / 4; rw [sub_self, abs_zero]; positivity
      filter_upwards [hopen.mem_nhds hs_in] with t ht
      have ht_lt : |t - s| < δ_step / 4 := ht
      let u := s / (m : ℝ)
      let d := (t - s) / (m : ℝ)
      have hu_lt : |u| < 3 / 4 * δ_step := by dsimp [u]; linarith
      have hd_lt : |d| < 3 / 4 * δ_step := by
        dsimp [d]; rw [abs_div, abs_of_pos hm_pos]
        have h1 : |t - s| / (m : ℝ) ≤ |t - s| := div_le_self (abs_nonneg _) (by exact_mod_cast hm1)
        linarith
      have hud_lt : |u + d| < 3 / 4 * δ_step := by
        have h1 := abs_add_le u d
        have hd_q : |d| ≤ δ_step / 4 := by
          dsimp [d]; rw [abs_div, abs_of_pos hm_pos]
          exact le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast hm1)) ht_lt.le
        dsimp [u] at h1 ⊢
        linarith
      have hts_eq : t / (m : ℝ) = u + d := by dsimp [u, d]; ring
      rw [hflow_eq_fixed m hm1 t (by rw [hts_eq]; exact hud_lt) x,
          hflow_eq_fixed m hm1 s hu_lt x, hts_eq]
      have hcomm : ∀ z : E, flow_small d (flow_small u z) = flow_small u (flow_small d z) := by
        intro z
        rw [← hflow_small_add d u hd_lt hu_lt (by rwa [add_comm]) z,
            ← hflow_small_add u d hu_lt hd_lt hud_lt z, add_comm]
      have hcomm_d : ∀ j : ℕ, ∀ w : E,
          flow_small u (((flow_small d)^[j]) w) = ((flow_small d)^[j]) (flow_small u w) := by
        intro j
        induction j with
        | zero => intro w; simp
        | succ j ihj =>
            intro w
            simp only [Function.iterate_succ_apply']
            rw [← hcomm, ihj]
      have hpow_prod : ∀ k : ℕ,
          ((flow_small (u + d))^[k]) x = ((flow_small d)^[k]) (((flow_small u)^[k]) x) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            simp only [Function.iterate_succ_apply']
            rw [ih]
            have hstep1 : flow_small (u + d) (((flow_small d)^[k]) (((flow_small u)^[k]) x)) =
                flow_small d (flow_small u (((flow_small d)^[k]) (((flow_small u)^[k]) x))) := by
              rw [add_comm u d, hflow_small_add d u hd_lt hu_lt (by rwa [add_comm])]
            rw [hstep1, hcomm_d k]
      rw [hpow_prod m]
      have hts_lt : |t - s| < 3 / 4 * δ_step := by linarith
      dsimp [d, u]
      rw [hiter_small m hm1 (t - s) hts_lt]
    have hd_sub : HasDerivAt (fun t => flow_small (t - s) (flow s x))
        (V (flow_small (s - s) (flow s x))) s := by
      simpa using (hflow_small_deriv (s - s)
        (by rw [sub_self, abs_zero]; exact h34δ_pos) (flow s x)).comp_sub_const s s
    rw [sub_self, hflow_small_zero] at hd_sub
    exact hd_sub.congr_of_eventuallyEq hev_shift
  have hflow_group : ∀ s₁ s₂ : ℝ, ∀ x : E, flow (s₁ + s₂) x = flow s₁ (flow s₂ x) := by
    intro s₁ s₂ x
    have heq := ODE_solution_unique_univ
      (v := fun _ : ℝ => V) (s := fun _ : ℝ => (univ : Set E)) (K := K_nn) (t₀ := (0 : ℝ))
      (f := fun t => flow (t + s₂) x)
      (g := fun t => flow t (flow s₂ x))
      (fun _ => hV_lip.lipschitzOnWith)
      (fun t => ⟨(hflow_deriv (t + s₂) x).comp_add_const t s₂, trivial⟩)
      (fun t => ⟨hflow_deriv t (flow s₂ x), trivial⟩)
      (by simp [hflow_zero])
    exact congrFun heq s₁
  exact ⟨flow, hflow_cd, hflow_zero, hflow_deriv, hflow_group⟩

/-! ### 1B. 20D Geodesic + Parallel Orthonormal Frame System and Observer Energy Growth `b_U` -/

/-- Joint 20D Euclidean state `(q, e_0, e_1, e_2, e_3)` encoding spacetime position
`q ∈ SpacetimePt4` (`0..3`), tangent vector `U = e_0` (`4..7`), and spatial parallel triad
`e_1, e_2, e_3` (`8..19`). -/
abbrev State20 : Type := EuclideanSpace ℝ (Fin 20)

/-- Standard unit basis vector `e_k` (`k : Fin 20`) of `State20`. -/
def basisState20 (k : Fin 20) : State20 :=
  (WithLp.equiv 2 (Fin 20 → ℝ)).symm (Pi.single k 1)

/-- Index `4 * (a + 1) + μ` inside `Fin 20` for frame slot `a : Fin 4` and component `μ : Fin 4`. -/
def frameIdx20 (a μ : Fin 4) : Fin 20 :=
  ⟨4 * (a.val + 1) + μ.val, by omega⟩

/-- Continuous linear extraction of the spacetime position `q : SpacetimePt4` from `State20`,
defined via `PiLp` continuous linear maps so its normed-space instances match `SpacetimePt4`
definitionally. -/
def state20Pos : State20 →L[ℝ] SpacetimePt4 :=
  ∑ μ : Fin 4,
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisE4 μ)).comp
      (EuclideanSpace.proj ⟨μ.val, by omega⟩)

lemma piLp_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
  _root_.map_sum (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) f s

lemma state20Pos_apply (z : State20) (μ : Fin 4) :
    (state20Pos z) μ = z ⟨μ.val, by omega⟩ := by
  dsimp [state20Pos]
  rw [_root_.sum_apply, piLp_sum_apply]
  rw [Finset.sum_eq_single μ]
  · change (z ⟨μ.val, by omega⟩ • basisE4 μ) μ = z ⟨μ.val, by omega⟩
    simp [PiLp.smul_apply, basisE4]
  · intro ν _ hne
    change (z ⟨ν.val, by omega⟩ • basisE4 ν) μ = 0
    simp [PiLp.smul_apply, basisE4]
    intro hμν; exact (hne hμν.symm).elim
  · intro h; exact (h (Finset.mem_univ μ)).elim

/-- Continuous linear extraction of component `μ : Fin 4` of frame vector `e_a` (`a : Fin 4`,
with `a = 0` representing the geodesic velocity `U`) from `State20`. -/
def state20FrameComp (a μ : Fin 4) : State20 →L[ℝ] ℝ :=
  EuclideanSpace.proj (frameIdx20 a μ)

/-- Frame vector `e_a(z) : Fin 4 → ℝ` (`a : Fin 4`) extracted from `z : State20`. -/
def state20Frame (z : State20) (a : Fin 4) : Fin 4 → ℝ :=
  fun μ => z (frameIdx20 a μ)

/-- Assemble `q : SpacetimePt4` and `frame : Fin 4 → Fin 4 → ℝ` into `State20`. -/
def mkState20 (q : SpacetimePt4) (frame : Fin 4 → Fin 4 → ℝ) : State20 :=
  (∑ μ : Fin 4, q μ • basisState20 ⟨μ.val, by omega⟩) +
    ∑ a : Fin 4, ∑ μ : Fin 4, frame a μ • basisState20 (frameIdx20 a μ)

@[simp]
lemma state20Pos_mkState20 (q : SpacetimePt4) (frame : Fin 4 → Fin 4 → ℝ) :
    state20Pos (mkState20 q frame) = q := by
  ext μ
  rw [state20Pos_apply]
  change (∑ ν : Fin 4, q ν • basisState20 ⟨ν.val, by omega⟩) ⟨μ.val, by omega⟩ +
      (∑ a : Fin 4, ∑ ν : Fin 4, frame a ν • basisState20 (frameIdx20 a ν)) ⟨μ.val, by omega⟩ = q μ
  rw [piLp_sum_apply, piLp_sum_apply]
  have hsecond : (∑ a : Fin 4, (∑ ν : Fin 4, frame a ν • basisState20 (frameIdx20 a ν))
      ⟨μ.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [piLp_sum_apply]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hne : (⟨μ.val, by omega⟩ : Fin 20) ≠ frameIdx20 a ν := by
      intro h; have hv := congrArg Fin.val h; dsimp [frameIdx20] at hv; omega
    simp [PiLp.smul_apply, basisState20]
    intro h; exact (hne h).elim
  rw [hsecond, add_zero]
  rw [Finset.sum_eq_single μ]
  · simp [PiLp.smul_apply, basisState20]
  · intro ν _ hne
    simp [PiLp.smul_apply, basisState20]
    intro h; exact (hne (Fin.ext h.symm)).elim
  · intro h; exact (h (Finset.mem_univ μ)).elim

@[simp]
lemma state20Frame_mkState20 (q : SpacetimePt4) (frame : Fin 4 → Fin 4 → ℝ) (a μ : Fin 4) :
    state20Frame (mkState20 q frame) a μ = frame a μ := by
  change (∑ ν : Fin 4, q ν • basisState20 ⟨ν.val, by omega⟩) (frameIdx20 a μ) +
      (∑ b : Fin 4, ∑ ν : Fin 4, frame b ν • basisState20 (frameIdx20 b ν)) (frameIdx20 a μ) = frame a μ
  rw [piLp_sum_apply, piLp_sum_apply]
  have hfirst : (∑ ν : Fin 4, (q ν • basisState20 ⟨ν.val, by omega⟩) (frameIdx20 a μ)) = 0 := by
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hne : frameIdx20 a μ ≠ ⟨ν.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp [frameIdx20] at hv; omega
    simp [PiLp.smul_apply, basisState20]
    intro h; exact (hne h).elim
  rw [hfirst, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [piLp_sum_apply, Finset.sum_eq_single μ]
    · simp [PiLp.smul_apply, basisState20]
    · intro ν _ hne
      have hne20 : frameIdx20 a μ ≠ frameIdx20 a ν := by
        intro h; apply hne; ext; have hv := congrArg Fin.val h; dsimp [frameIdx20] at hv; omega
      simp [PiLp.smul_apply, basisState20]
      intro h; exact (hne20 h).elim
    · intro h; exact (h (Finset.mem_univ μ)).elim
  · intro b _ hne
    rw [piLp_sum_apply]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hne20 : frameIdx20 a μ ≠ frameIdx20 b ν := by
      intro h; apply hne; ext; have hv := congrArg Fin.val h; dsimp [frameIdx20] at hv; omega
    simp [PiLp.smul_apply, basisState20]
    intro h; exact (hne20 h).elim
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Geodesic + parallel-transport autonomous vector field on `State20`:
`q'^μ = e_0^μ`, `(e_a)'^μ = - ∑_{α, β} Γ^μ_{α β}(q) e_0^α e_a^β` (`a = 0, 1, 2, 3`). -/
def geodesicFrameSpray20 (g4 : Sym2Field4) (z : State20) : State20 :=
  mkState20
    (∑ μ : Fin 4, state20Frame z 0 μ • basisE4 μ)
    (fun a μ =>
      - ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g4 (state20Pos z) μ α β * state20Frame z 0 α * state20Frame z a β)

/-- `geodesicFrameSpray20 g4` is `C^∞` on `{z : State20 | state20Pos z ∈ U}` for any open `C^∞`
Lorentzian metric domain `(U, g4)`. -/
lemma contDiffOn_geodesicFrameSpray20 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (geodesicFrameSpray20 g4) (state20Pos ⁻¹' U) := by
  have hinv : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdg : ∀ γ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => g4 q α β)) U := by
    intro γ α β
    exact contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU (n := m) ((hg4 α β).of_le (by simp)) γ
  have hΓ : ∀ ρ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => christoffel4 g4 p ρ α β) U := by
    intro ρ α β
    unfold christoffel4
    refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
    exact (hinv ρ σ).mul (((hdg α β σ).add (hdg β α σ)).sub (hdg σ α β))
  have hrewrite : geodesicFrameSpray20 g4 =
      fun z : State20 =>
        (∑ μ : Fin 4, state20FrameComp 0 μ z • basisState20 ⟨μ.val, by omega⟩) +
          ∑ a : Fin 4, ∑ μ : Fin 4,
            (- ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 g4 (state20Pos z) μ α β *
                  state20FrameComp 0 α z * state20FrameComp a β z) •
              basisState20 (frameIdx20 a μ) := by
    ext z k
    dsimp [geodesicFrameSpray20, mkState20, state20FrameComp, state20Frame]
    congr 1
    have hsum_eq : ∀ μ : Fin 4, (∑ ν : Fin 4, z (frameIdx20 0 ν) • basisE4 ν) μ =
        z (frameIdx20 0 μ) := by
      intro μ
      rw [piLp_sum_apply, Finset.sum_eq_single μ]
      · simp [PiLp.smul_apply, basisE4]
      · intro ν _ hne
        simp [PiLp.smul_apply, basisE4]
        intro hμν; exact (hne hμν.symm).elim
      · intro h; exact (h (Finset.mem_univ μ)).elim
    simp_rw [hsum_eq]
  rw [hrewrite]
  refine (ContDiffOn.sum fun μ _ =>
      (state20FrameComp 0 μ).contDiff.contDiffOn.smul
        (contDiffOn_const (c := basisState20 ⟨μ.val, by omega⟩))).add
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun μ _ => ?_)
  have hcoeff_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : State20 => - ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g4 (state20Pos z) μ α β *
            state20FrameComp 0 α z * state20FrameComp a β z)
      (state20Pos ⁻¹' U) := by
    refine ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_)
    have hΓ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : State20 => christoffel4 g4 (state20Pos z) μ α β)
        (state20Pos ⁻¹' U) :=
      (hΓ μ α β).comp state20Pos.contDiff.contDiffOn (fun _ hz => hz)
    exact (hΓ_comp.mul (state20FrameComp 0 α).contDiff.contDiffOn).mul
      (state20FrameComp a β).contDiff.contDiffOn
  exact hcoeff_cd.smul (contDiffOn_const (c := basisState20 (frameIdx20 a μ)))

/-- **Conservation of All `g4`-Inner Products Along `geodesicFrameSpray20`**:
Along any `C¹` integral curve `z : ℝ → State20` of `geodesicFrameSpray20 g4` on `[s₁, s₂]` whose
positions `state20Pos (z s)` lie in an open `C¹` Lorentzian region `(U, g4)`, every pairwise metric
inner product `g4(q(s))(e_a(s), e_b(s))` is constant on `[s₁, s₂]`. -/
lemma geodesicFrameSpray20_inner_const {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) {z : ℝ → State20}
    (hz_in : ∀ s ∈ Icc s₁ s₂, state20Pos (z s) ∈ U)
    (hz_ode : ∀ s ∈ Icc s₁ s₂,
      HasDerivWithinAt z (geodesicFrameSpray20 g4 (z s)) (Icc s₁ s₂) s)
    (a b : Fin 4) {s : ℝ} (hs : s ∈ Icc s₁ s₂) :
    dotProduct (state20Frame (z s) a) ((g4 (state20Pos (z s))).mulVec (state20Frame (z s) b)) =
      dotProduct (state20Frame (z s₁) a)
        ((g4 (state20Pos (z s₁))).mulVec (state20Frame (z s₁) b)) := by
  let M_ab : ℝ → ℝ := fun τ =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      g4 (state20Pos (z τ)) μ ν * state20Frame (z τ) a μ * state20Frame (z τ) b ν
  have hM_eq : ∀ τ, M_ab τ =
      dotProduct (state20Frame (z τ) a) ((g4 (state20Pos (z τ))).mulVec (state20Frame (z τ) b)) := by
    intro τ
    simp only [M_ab, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [← hM_eq s, ← hM_eq s₁]
  have hd_zero : ∀ τ ∈ Icc s₁ s₂, HasDerivWithinAt M_ab 0 (Icc s₁ s₂) τ := by
    intro τ hτ
    let q := state20Pos (z τ)
    have hqU : q ∈ U := hz_in τ hτ
    have hq_deriv : HasDerivWithinAt (fun r => state20Pos (z r))
        (∑ α : Fin 4, state20Frame (z τ) 0 α • basisE4 α) (Icc s₁ s₂) τ := by
      have h1 : HasDerivWithinAt (fun r => state20Pos (z r))
          (state20Pos (geodesicFrameSpray20 g4 (z τ))) (Icc s₁ s₂) τ :=
        state20Pos.hasFDerivAt.comp_hasDerivWithinAt τ (hz_ode τ hτ)
      simpa [geodesicFrameSpray20] using h1
    have he_deriv : ∀ (c μ : Fin 4),
        HasDerivWithinAt (fun r => state20Frame (z r) c μ)
          (- ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g4 q μ α β * state20Frame (z τ) 0 α * state20Frame (z τ) c β)
          (Icc s₁ s₂) τ := by
      intro c μ
      have h1 : HasDerivWithinAt (fun r => state20FrameComp c μ (z r))
          (state20FrameComp c μ (geodesicFrameSpray20 g4 (z τ))) (Icc s₁ s₂) τ :=
        (state20FrameComp c μ).hasFDerivAt.comp_hasDerivWithinAt τ (hz_ode τ hτ)
      have hval : state20FrameComp c μ (geodesicFrameSpray20 g4 (z τ)) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g4 q μ α β * state20Frame (z τ) 0 α * state20Frame (z τ) c β :=
        state20Frame_mkState20 _ _ c μ
      rw [hval] at h1
      exact h1
    have hg_deriv : ∀ (μ ν : Fin 4),
        HasDerivWithinAt (fun r => g4 (state20Pos (z r)) μ ν)
          (∑ α : Fin 4, pderivE4 α (fun p => g4 p μ ν) q * state20Frame (z τ) 0 α)
          (Icc s₁ s₂) τ := by
      intro μ ν
      have hdiff : DifferentiableAt ℝ (fun p => g4 p μ ν) q :=
        differentiableAt_of_contDiffOn hU le_rfl (hg4 μ ν) hqU
      have hcomp : HasDerivWithinAt ((fun p => g4 p μ ν) ∘ (fun r => state20Pos (z r)))
          ((fderiv ℝ (fun p => g4 p μ ν) q) (∑ α : Fin 4, state20Frame (z τ) 0 α • basisE4 α))
          (Icc s₁ s₂) τ :=
        hdiff.hasFDerivAt.comp_hasDerivWithinAt τ hq_deriv
      have hval : (fderiv ℝ (fun p => g4 p μ ν) q)
            (∑ α : Fin 4, state20Frame (z τ) 0 α • basisE4 α) =
          ∑ α : Fin 4, pderivE4 α (fun p => g4 p μ ν) q * state20Frame (z τ) 0 α := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hcomp
    have hsum_d : HasDerivWithinAt M_ab
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((∑ α : Fin 4, pderivE4 α (fun p => g4 p μ ν) q * state20Frame (z τ) 0 α) *
              state20Frame (z τ) a μ +
            g4 q μ ν *
              (- ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 g4 q μ α β * state20Frame (z τ) 0 α * state20Frame (z τ) a β)) *
              state20Frame (z τ) b ν +
           (g4 q μ ν * state20Frame (z τ) a μ) *
              (- ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 g4 q ν α β * state20Frame (z τ) 0 α * state20Frame (z τ) b β)))
        (Icc s₁ s₂) τ := by
      dsimp [M_ab]
      refine HasDerivWithinAt.fun_sum fun μ _ => HasDerivWithinAt.fun_sum fun ν _ => ?_
      exact ((hg_deriv μ ν).mul (he_deriv a μ)).mul (he_deriv b ν)
    convert hsum_d using 1
    have hcompat : ∀ α μ ν : Fin 4, pderivE4 α (fun p => g4 p μ ν) q =
        (∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ α μ) +
        (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ α ν) :=
      fun α μ ν => pderivE4_g4_eq_christoffel4 hU hlor hqU α μ ν
    have hsym_q : ∀ μ ν : Fin 4, g4 q μ ν = g4 q ν μ := fun μ ν =>
      congrFun (congrFun (hlor.symm q hqU).eq ν) μ
    -- Cancel cleanly by pulling `α` to the outer sum (`∑ α, ∑ μ, ∑ ν, ∑ ρ`) and swapping `μ ↔ ρ` / `ν ↔ ρ`!
    symm
    have hpull_α :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((∑ α : Fin 4, pderivE4 α (fun p => g4 p μ ν) q * state20Frame (z τ) 0 α) *
              state20Frame (z τ) a μ +
            g4 q μ ν *
              (- ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 g4 q μ α β * state20Frame (z τ) 0 α * state20Frame (z τ) a β)) *
              state20Frame (z τ) b ν +
           (g4 q μ ν * state20Frame (z τ) a μ) *
              (- ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 g4 q ν α β * state20Frame (z τ) 0 α * state20Frame (z τ) b β))) =
        ∑ α : Fin 4, state20Frame (z τ) 0 α *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            ((∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ α μ *
                state20Frame (z τ) a μ * state20Frame (z τ) b ν) +
             (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ α ν *
                state20Frame (z τ) a μ * state20Frame (z τ) b ν) -
             (∑ ρ : Fin 4, g4 q μ ν * christoffel4 g4 q μ α ρ *
                state20Frame (z τ) a ρ * state20Frame (z τ) b ν) -
             (∑ ρ : Fin 4, g4 q μ ν * christoffel4 g4 q ν α ρ *
                state20Frame (z τ) a μ * state20Frame (z τ) b ρ))) := by
      have hinner : ∀ μ ν : Fin 4,
          (((∑ α : Fin 4, pderivE4 α (fun p => g4 p μ ν) q * state20Frame (z τ) 0 α) *
              state20Frame (z τ) a μ +
            g4 q μ ν *
              (- ∑ α : Fin 4, ∑ ρ : Fin 4,
                  christoffel4 g4 q μ α ρ * state20Frame (z τ) 0 α * state20Frame (z τ) a ρ)) *
              state20Frame (z τ) b ν +
           (g4 q μ ν * state20Frame (z τ) a μ) *
              (- ∑ α : Fin 4, ∑ ρ : Fin 4,
                  christoffel4 g4 q ν α ρ * state20Frame (z τ) 0 α * state20Frame (z τ) b ρ)) =
          ∑ α : Fin 4, state20Frame (z τ) 0 α *
            ((∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ α μ *
                state20Frame (z τ) a μ * state20Frame (z τ) b ν) +
             (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ α ν *
                state20Frame (z τ) a μ * state20Frame (z τ) b ν) -
             (∑ ρ : Fin 4, g4 q μ ν * christoffel4 g4 q μ α ρ *
                state20Frame (z τ) a ρ * state20Frame (z τ) b ν) -
             (∑ ρ : Fin 4, g4 q μ ν * christoffel4 g4 q ν α ρ *
                state20Frame (z τ) a μ * state20Frame (z τ) b ρ)) := by
        intro μ ν
        simp_rw [hcompat]
        simp only [add_mul, mul_add, neg_mul, mul_neg, sub_eq_add_neg,
          Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun ν α => state20Frame (z τ) 0 α * _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [hpull_α]
    refine Finset.sum_eq_zero fun α _ => ?_
    suffices hzero : (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ α μ *
            state20Frame (z τ) a μ * state20Frame (z τ) b ν) +
         (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ α ν *
            state20Frame (z τ) a μ * state20Frame (z τ) b ν) -
         (∑ ρ : Fin 4, g4 q μ ν * christoffel4 g4 q μ α ρ *
            state20Frame (z τ) a ρ * state20Frame (z τ) b ν) -
         (∑ ρ : Fin 4, g4 q μ ν * christoffel4 g4 q ν α ρ *
            state20Frame (z τ) a μ * state20Frame (z τ) b ρ))) = 0 by
      rw [hzero, mul_zero]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hc1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          g4 q μ ν * christoffel4 g4 q μ α ρ * state20Frame (z τ) a ρ * state20Frame (z τ) b ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          g4 q ν ρ * christoffel4 g4 q ρ α μ * state20Frame (z τ) a μ * state20Frame (z τ) b ν) := by
      calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
              g4 q μ ν * christoffel4 g4 q μ α ρ * state20Frame (z τ) a ρ * state20Frame (z τ) b ν)
          = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
              g4 q μ ν * christoffel4 g4 q μ α ρ * state20Frame (z τ) a ρ * state20Frame (z τ) b ν :=
            Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              g4 q μ ν * christoffel4 g4 q μ α ρ * state20Frame (z τ) a ρ * state20Frame (z τ) b ν :=
            Finset.sum_comm
        _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
              g4 q ν μ * christoffel4 g4 q μ α ρ * state20Frame (z τ) a ρ * state20Frame (z τ) b ν := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
            rw [hsym_q μ ν]
    have hc2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          g4 q μ ν * christoffel4 g4 q ν α ρ * state20Frame (z τ) a μ * state20Frame (z τ) b ρ) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          g4 q μ ρ * christoffel4 g4 q ρ α ν * state20Frame (z τ) a μ * state20Frame (z τ) b ν) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      exact Finset.sum_comm
    rw [hc1, hc2]
    ring
  have hM_cont : ContinuousOn M_ab (Icc s₁ s₂) := fun τ hτ =>
    (hd_zero τ hτ).continuousWithinAt
  have hmono : MonotoneOn M_ab (Icc s₁ s₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₁ s₂) hM_cont
      (fun τ hτ => (hd_zero τ (interior_subset hτ)).mono interior_subset)
      (fun _ _ => le_rfl)
  have hanti : AntitoneOn M_ab (Icc s₁ s₂) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₁ s₂) hM_cont
      (fun τ hτ => (hd_zero τ (interior_subset hτ)).mono interior_subset)
      (fun _ _ => le_rfl)
  have hs₁_mem : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, hs₁₂⟩
  exact le_antisymm (hanti hs₁_mem hs hs.1) (hmono hs₁_mem hs hs.1)


/-- Algebraic Cauchy-Schwarz bound for the geodesic observer-energy variation:
for any unit timelike vector `u` (`g(u, u) = -1`) with `b = -g(u, T) ≥ 1` at `p ∈ U`,
`|- ∑_{μ, ν, α} g_{μ ν}(p) u^μ (∇_α T^ν)(p) u^α| ≤ 2 b² |∇T(p)|_{G_T}`. -/
lemma abs_observer_pairing_covDeriv_le {g4 : Sym2Field4} {U_dom : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U_dom) {p : SpacetimePt4} (hp : p ∈ U_dom)
    (hT_unit : dotProduct (admObserverVec4 g4 p) ((g4 p).mulVec (admObserverVec4 g4 p)) = -1)
    {u : Fin 4 → ℝ} (hu_unit : dotProduct u ((g4 p).mulVec u) = -1)
    (hb_ge1 : 1 ≤ - dotProduct u ((g4 p).mulVec (admObserverVec4 g4 p))) :
    let b := - dotProduct u ((g4 p).mulVec (admObserverVec4 g4 p))
    |- ∑ μ : Fin 4, ∑ ν : Fin 4,
        g4 p μ ν * u μ * (∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * u α)| ≤
      2 * b ^ 2 * observerDeformationNorm4 g4 p := by
  intro b
  obtain ⟨E_T, hET_unit, hET0, hET_GT_inv, hET_GT, hET_g, _⟩ :=
    exists_adaptedLorentzianFrame4 hlor hp hT_unit
  have hEEinv : E_T * E_T⁻¹ = 1 := Matrix.mul_nonsing_inv E_T hET_unit
  let c : Fin 4 → ℝ := E_T⁻¹.mulVec u
  have hu_c : u = E_T.mulVec c := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hT_e0 : admObserverVec4 g4 p = E_T.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext μ; simpa [Matrix.mulVec, dotProduct] using (hET0 μ).symm
  have hbilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (E_T.mulVec x) ((g4 p).mulVec (E_T.mulVec y)) =
        -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    intro x y
    have h1 : dotProduct (E_T.mulVec x) ((g4 p).mulVec (E_T.mulVec y)) =
        dotProduct x ((E_Tᵀ * g4 p * E_T).mulVec y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hET_g]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]; norm_num
  have hc_unit : -(c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 = -1 := by
    have h1 := hu_unit; rw [hu_c, hbilin c c] at h1; linarith
  have hc0_b : c 0 = b := by
    dsimp [b]; rw [hu_c, hT_e0, hbilin]; simp
  have hc_eucl_sq : ∑ k : Fin 4, (c k) ^ 2 ≤ 2 * b ^ 2 := by
    simp only [Fin.sum_univ_four]; rw [← hc0_b] at *; linarith [hc_unit, hb_ge1]
  let NablaT : Matrix (Fin 4) (Fin 4) ℝ :=
    fun ν α => covDerivVec4 g4 (admObserverVec4 g4) p α ν
  let D : Matrix (Fin 4) (Fin 4) ℝ := E_T⁻¹ * NablaT * E_T
  let val : ℝ := - ∑ μ : Fin 4, ∑ ν : Fin 4,
    g4 p μ ν * u μ * (∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * u α)
  have hval_eq_D : val = - (-(c 0 * (D.mulVec c) 0) +
      c 1 * (D.mulVec c) 1 + c 2 * (D.mulVec c) 2 + c 3 * (D.mulVec c) 3) := by
    have hw_eq : (fun ν : Fin 4 => ∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * u α) =
        E_T.mulVec (D.mulVec c) := by
      have h1 : (fun ν : Fin 4 => ∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * u α) =
          NablaT.mulVec u := rfl
      rw [h1, hu_c]
      have hmat : NablaT * E_T = E_T * D := by
        dsimp [D]
        calc NablaT * E_T = (1 * NablaT) * E_T := by rw [Matrix.one_mul]
          _ = ((E_T * E_T⁻¹) * NablaT) * E_T := by rw [hEEinv]
          _ = E_T * (E_T⁻¹ * NablaT * E_T) := by simp only [Matrix.mul_assoc]
      calc NablaT.mulVec (E_T.mulVec c)
          = (NablaT * E_T).mulVec c := Matrix.mulVec_mulVec c NablaT E_T
        _ = (E_T * D).mulVec c := by rw [hmat]
        _ = E_T.mulVec (D.mulVec c) := (Matrix.mulVec_mulVec c E_T D).symm
    have hdot : val = - dotProduct u ((g4 p).mulVec (E_T.mulVec (D.mulVec c))) := by
      rw [← hw_eq]
      dsimp [val, dotProduct, Matrix.mulVec]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun μ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hdot, hu_c, hbilin]
  have hD_frob : ∑ m : Fin 4, ∑ l : Fin 4, (D m l) ^ 2 = observerDeformationNormSq4 g4 p := by
    have hGT_eq : observerRiemannianMetric4 g4 p = (E_T⁻¹)ᵀ * E_T⁻¹ := by
      have h2 : unitObserverMetric4 g4 p (admObserverVec4 g4 p) = observerRiemannianMetric4 g4 p := rfl
      have h1 : E_Tᵀ * observerRiemannianMetric4 g4 p * E_T = 1 := by rwa [← h2]
      have hEinvT : (E_Tᵀ)⁻¹ * E_Tᵀ = 1 := by
        rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
      calc observerRiemannianMetric4 g4 p
          = ((E_Tᵀ)⁻¹ * E_Tᵀ) * observerRiemannianMetric4 g4 p * (E_T * E_T⁻¹) := by
              rw [hEinvT, hEEinv, Matrix.one_mul, Matrix.mul_one]
        _ = (E_Tᵀ)⁻¹ * (E_Tᵀ * observerRiemannianMetric4 g4 p * E_T) * E_T⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (E_T⁻¹)ᵀ * E_T⁻¹ := by
              rw [h1, Matrix.mul_one, Matrix.transpose_nonsing_inv]
    have hGT_inv_eq : observerRiemannianInv4 g4 p = E_T * E_Tᵀ := by
      have h2 : unitObserverInv4 g4 p (admObserverVec4 g4 p) = observerRiemannianInv4 g4 p := rfl
      exact h2.symm.trans hET_GT_inv.symm
    calc (∑ m : Fin 4, ∑ l : Fin 4, (D m l) ^ 2)
        = (Dᵀ * D).trace := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
            exact Finset.sum_comm
      _ = (E_Tᵀ * NablaTᵀ * ((E_T⁻¹)ᵀ * E_T⁻¹) * NablaT * E_T).trace := by
            dsimp [D]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((E_T * E_Tᵀ) * (NablaTᵀ * observerRiemannianMetric4 g4 p * NablaT)).trace := by
            rw [← hGT_eq]
            have hcyc := Matrix.trace_mul_comm
              (E_Tᵀ * NablaTᵀ * observerRiemannianMetric4 g4 p * NablaT) E_T
            rw [hcyc]; simp only [Matrix.mul_assoc]
      _ = (observerRiemannianInv4 g4 p * (NablaTᵀ * observerRiemannianMetric4 g4 p * NablaT)).trace := by
            rw [hGT_inv_eq]
      _ = observerDeformationNormSq4 g4 p := by
            unfold observerDeformationNormSq4
            have htr_exp : (observerRiemannianInv4 g4 p *
                (NablaTᵀ * observerRiemannianMetric4 g4 p * NablaT)).trace =
                ∑ α : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
                  observerRiemannianInv4 g4 p α β *
                    ((NablaT μ β * observerRiemannianMetric4 g4 p μ ν) * NablaT ν α) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
                Finset.mul_sum, Finset.sum_mul]
            have hGI_sym : ∀ α β : Fin 4,
                observerRiemannianInv4 g4 p β α = observerRiemannianInv4 g4 p α β := by
              intro α β; rw [hGT_inv_eq]; simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
            rw [htr_exp]
            dsimp [NablaT]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hGI_sym α β]; ring
  have hDc_sq : ∑ m : Fin 4, ((D.mulVec c) m) ^ 2 ≤
      (∑ m : Fin 4, ∑ l : Fin 4, (D m l) ^ 2) * (∑ l : Fin 4, (c l) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp [Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => D m l) c
  have hval_sq : val ^ 2 ≤ (∑ m : Fin 4, (c m) ^ 2) * (∑ m : Fin 4, ((D.mulVec c) m) ^ 2) := by
    let c_sgn : Fin 4 → ℝ := fun m => if m = 0 then - c 0 else c m
    have hv_sum : val = - ∑ m : Fin 4, c_sgn m * (D.mulVec c) m := by
      rw [hval_eq_D]; simp [c_sgn, Fin.sum_univ_four]
    have hc_sgn_sq : ∑ m : Fin 4, (c_sgn m) ^ 2 = ∑ m : Fin 4, (c m) ^ 2 := by
      simp [c_sgn, Fin.sum_univ_four]
    rw [hv_sum, neg_sq, ← hc_sgn_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c_sgn (D.mulVec c)
  have hdef_nn : 0 ≤ observerDeformationNormSq4 g4 p := by
    rw [← hD_frob]; exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hprod_sq : val ^ 2 ≤ (2 * b ^ 2 * observerDeformationNorm4 g4 p) ^ 2 := by
    calc val ^ 2
        ≤ (∑ m : Fin 4, (c m) ^ 2) * (∑ m : Fin 4, ((D.mulVec c) m) ^ 2) := hval_sq
      _ ≤ (∑ m : Fin 4, (c m) ^ 2) *
          ((∑ m : Fin 4, ∑ l : Fin 4, (D m l) ^ 2) * (∑ l : Fin 4, (c l) ^ 2)) :=
          mul_le_mul_of_nonneg_left hDc_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ m : Fin 4, (c m) ^ 2) ^ 2 * observerDeformationNormSq4 g4 p := by
          rw [hD_frob]; ring
      _ ≤ (2 * b ^ 2) ^ 2 * (observerDeformationNorm4 g4 p) ^ 2 := by
          refine mul_le_mul
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc_eucl_sq 2)
            (by unfold observerDeformationNorm4; exact (Real.sq_sqrt hdef_nn).symm.le)
            hdef_nn (by positivity)
      _ = (2 * b ^ 2 * observerDeformationNorm4 g4 p) ^ 2 := by ring
  have hrhs_nn : 0 ≤ 2 * b ^ 2 * observerDeformationNorm4 g4 p :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hprod_sq hrhs_nn)

/-- **Observer Energy Growth and Positive Time-Speed Bound Along In-Cone Unit Normal Geodesics**:
Along any `C¹` integral curve `z : ℝ → State20` of `geodesicFrameSpray20 g4` on `[0, s₁]` (`0 ≤ s₁`)
starting at `q(0) = (-a, y)` (`0 < a ≤ R`, `‖y‖ ≤ a`) with initial velocity
`e_0(0) = admObserverVec4 g4 (q(0))` and remaining inside `shrinkingCone4 R` on `[0, s₁]`, writing
`U(s) := state20Frame (z s) 0` and `b_U(s) := - dotProduct (U s) ((g4 (q s)).mulVec (T (q s)))`:
1. `dotProduct (U s) ((g4 (q s)).mulVec (U s)) = -1` and `b_U(s) = admLapse4 g4 (q s) * U(s) 0 ≥ 1`;
2. `HasDerivWithinAt (fun s => (q s) 0) (b_U s / admLapse4 g4 (q s)) (Icc 0 s₁) s` and
   `Λ⁻¹ ≤ U(s) 0`;
3. `b_U(s) ≤ Real.exp (2 * Λ * ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t)` for all
   `s ∈ [0, s₁]`. -/
lemma geodesicFrameSpray20_bU_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (_hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {a s₁ : ℝ} (_ha_pos : 0 < a) (ha_le : a ≤ R) (hs₁ : 0 ≤ s₁)
    {z : ℝ → State20}
    (hz0_pos : (state20Pos (z 0)) 0 = -a)
    (hz0_vel : state20Frame (z 0) 0 = admObserverVec4 (dev.pullbackMetric Φ) (state20Pos (z 0)))
    (hz_cone : ∀ s ∈ Icc 0 s₁, state20Pos (z s) ∈ shrinkingCone4 R)
    (hz_ode : ∀ s ∈ Icc 0 s₁,
      HasDerivWithinAt z (geodesicFrameSpray20 (dev.pullbackMetric Φ) (z s)) (Icc 0 s₁) s) :
    let g4 := dev.pullbackMetric Φ
    let q := fun s => state20Pos (z s)
    let U := fun s => state20Frame (z s) 0
    let b_U := fun s => - dotProduct (U s) ((g4 (q s)).mulVec (admObserverVec4 g4 (q s)))
    (∀ s ∈ Icc 0 s₁,
      dotProduct (U s) ((g4 (q s)).mulVec (U s)) = -1 ∧
      b_U s = admLapse4 g4 (q s) * U s 0 ∧
      1 ≤ b_U s ∧
      Λ⁻¹ ≤ U s 0 ∧
      HasDerivWithinAt (fun τ => (q τ) 0) (b_U s / admLapse4 g4 (q s)) (Icc 0 s₁) s ∧
      b_U s ≤ Real.exp (2 * Λ * ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t)) := by
  intro g4 q U b_U
  obtain ⟨hU_adm, hcone_sub, hvac_adm, hg4_cd, hT_cd, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hz_adm : ∀ s ∈ Icc 0 s₁, q s ∈ windowAdmOpen4 W := fun s hs => hcone_sub (hz_cone s hs)
  have hunit_all : ∀ s ∈ Icc 0 s₁, dotProduct (U s) ((g4 (q s)).mulVec (U s)) = -1 := by
    intro s hs
    have hconst := geodesicFrameSpray20_inner_const hU_adm
      (fun α β => (hg4_cd α β).of_le (by simp)) hvac_adm.lorentzian hs₁ hz_adm hz_ode 0 0 hs
    dsimp [U, q]
    rw [hconst, hz0_vel]
    exact (hpt_adm (q 0) (hz_adm 0 ⟨le_rfl, hs₁⟩)).2.1
  have hbU_eq : ∀ s ∈ Icc 0 s₁, b_U s = admLapse4 g4 (q s) * U s 0 := by
    intro s hs
    have hsym := hvac_adm.lorentzian.symm (q s) (hz_adm s hs)
    have hh := W.spatial_posDef (q s) (hz_cone s hs)
    have hn_pos := (hpt_adm (q s) (hz_adm s hs)).1
    obtain ⟨hcov, _⟩ := admObserverCovec4_eq_and_unit g4 (q s) hsym hh hn_pos
    have hmul_T : (g4 (q s)).mulVec (admObserverVec4 g4 (q s)) = admObserverCovec4 g4 (q s) := rfl
    dsimp [b_U]; rw [hmul_T]
    simp only [dotProduct, Fin.sum_univ_four, hcov]; simp; ring
  have hadm_fields := contDiffOn_adm_fields4 hU_adm hg4_cd hvac_adm.lorentzian
  have hsub_det : windowAdmOpen4 W ⊆
      windowAdmOpen4 W ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
    fun p hp => ⟨hp, hp.2.det_pos⟩
  have hn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (admLapse4 g4) (windowAdmOpen4 W) :=
    hadm_fields.2.2.2.2.1.mono hsub_det
  have hdef_cont : ContinuousOn (observerDeformationNorm4 g4) (windowAdmOpen4 W) :=
    hadm_fields.2.2.2.2.2.2.2.mono hsub_det
  have hz_cont : ContinuousOn z (Icc 0 s₁) := fun s hs => (hz_ode s hs).continuousWithinAt
  have hbU_cont : ContinuousOn b_U (Icc 0 s₁) := by
    refine ContinuousOn.congr (f := fun s => admLapse4 g4 (q s) * U s 0) ?_
      (fun s hs => hbU_eq s hs)
    exact (hn_cd.continuousOn.comp (state20Pos.continuous.comp_continuousOn hz_cont) hz_adm).mul
      ((state20FrameComp 0 0).continuous.comp_continuousOn hz_cont)
  have hb0 : b_U 0 = 1 := by
    dsimp [b_U, U, q]
    rw [hz0_vel, (hpt_adm (q 0) (hz_adm 0 ⟨le_rfl, hs₁⟩)).2.1]
    norm_num
  have hbU_pos : ∀ s ∈ Icc 0 s₁, 0 < b_U s := by
    intro s hs
    by_contra hnot
    have hle0 : b_U s ≤ 0 := not_lt.mp hnot
    have hivt : (0 : ℝ) ∈ b_U '' Icc 0 s := by
      apply intermediate_value_Icc' hs.1 (hbU_cont.mono (Icc_subset_Icc_right hs.2))
      exact ⟨hle0, by rw [hb0]; exact zero_le_one⟩
    rcases hivt with ⟨σ, hσ_sub, hσ_zero⟩
    have hσ : σ ∈ Icc 0 s₁ := ⟨hσ_sub.1, le_trans hσ_sub.2 hs.2⟩
    have hn_pos := (hpt_adm (q σ) (hz_adm σ hσ)).1
    have hU0_zero : U σ 0 = 0 := by
      have h1 := hbU_eq σ hσ; rw [hσ_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hn_pos.ne'
    have hsym := hvac_adm.lorentzian.symm (q σ) (hz_adm σ hσ)
    have hh := W.spatial_posDef (q σ) (hz_cone σ hσ)
    have hn0 := (W.lapse_bounds (q σ) (hz_cone σ hσ)).1
    have hquad := adm_quadForm_eq4 g4 (q σ) hsym hh hn0 (U σ)
    rw [hunit_all σ hσ, hU0_zero] at hquad
    simp only [sq, mul_zero, zero_mul, add_zero, zero_add] at hquad
    let v_sp : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => U σ (spatialIdx4 i)
    have hsp_nn : 0 ≤ dotProduct (fun i => U σ (spatialIdx4 i))
        ((admSpatialBlock4 g4 (q σ)).mulVec (fun i => U σ (spatialIdx4 i))) := by
      have hlow := (W.spatial_metric_bounds (q σ) (hz_cone σ hσ) v_sp).1
      exact le_trans (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (sq_nonneg _)) hlow
    linarith
  have hbU_ge1 : ∀ s ∈ Icc 0 s₁, 1 ≤ b_U s := fun s hs =>
    (two_observer_causal_flux_and_metric_bounds4 hvac_adm.lorentzian (hz_adm s hs)
      (hunit_all s hs) (hpt_adm (q s) (hz_adm s hs)).2.1 (hbU_pos s hs)).1
  have hq0_deriv : ∀ s ∈ Icc 0 s₁,
      HasDerivWithinAt (fun τ => (q τ) 0) (b_U s / admLapse4 g4 (q s)) (Icc 0 s₁) s := by
    intro s hs
    have hq_d : HasDerivWithinAt (fun τ => (coordCLM4 0 (state20Pos (z τ))))
        ((coordCLM4 0 ∘L state20Pos) (geodesicFrameSpray20 g4 (z s))) (Icc 0 s₁) s :=
      ((coordCLM4 0).comp state20Pos).hasFDerivAt.comp_hasDerivWithinAt s (hz_ode s hs)
    have hn_pos := (hpt_adm (q s) (hz_adm s hs)).1
    have hdiv_eq : b_U s / admLapse4 g4 (q s) = U s 0 := by
      rw [hbU_eq s hs, mul_div_cancel_left₀ _ hn_pos.ne']
    have hval : ((coordCLM4 0 ∘L state20Pos) (geodesicFrameSpray20 g4 (z s))) = U s 0 := by
      change (state20Pos (geodesicFrameSpray20 g4 (z s))) 0 = U s 0
      dsimp [geodesicFrameSpray20]
      rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single 0]
      · simp [PiLp.smul_apply, basisE4, U]
      · intro ν _ hne; simp [PiLp.smul_apply, basisE4]; intro h0ν; exact (hne h0ν.symm).elim
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hdiv_eq, ← hval]; exact hq_d
  have hU0_ge : ∀ s ∈ Icc 0 s₁, Λ⁻¹ ≤ U s 0 := by
    intro s hs
    have hn_pos := (hpt_adm (q s) (hz_adm s hs)).1
    have hn_le := (W.lapse_bounds (q s) (hz_cone s hs)).2.2
    have hb1 := hbU_ge1 s hs
    have heq := hbU_eq s hs
    have hU0_pos : 0 < U s 0 := by
      have hp := hbU_pos s hs; rw [heq] at hp
      exact (mul_pos_iff_of_pos_left hn_pos).mp hp
    rw [inv_le_iff_one_le_mul₀ hΛ_pos]
    calc (1 : ℝ) ≤ b_U s := hb1
      _ = admLapse4 g4 (q s) * U s 0 := heq
      _ ≤ Λ * U s 0 := mul_le_mul_of_nonneg_right hn_le hU0_pos.le
      _ = U s 0 * Λ := mul_comm _ _
  have hbU_deriv_le : ∀ s ∈ Icc 0 s₁,
      ∃ b' : ℝ, HasDerivWithinAt b_U b' (Icc 0 s₁) s ∧
        b' ≤ 2 * Λ * windowDeformationMax4 dev Φ ((q s) 0) *
          (b_U s / admLapse4 g4 (q s)) * b_U s := by
    intro s hs
    let p := q s
    have hp_adm : p ∈ windowAdmOpen4 W := hz_adm s hs
    have hp_cone : p ∈ shrinkingCone4 R := hz_cone s hs
    have hq_d : HasDerivWithinAt q (∑ α : Fin 4, U s α • basisE4 α) (Icc 0 s₁) s := by
      have h1 : HasDerivWithinAt q (state20Pos (geodesicFrameSpray20 g4 (z s))) (Icc 0 s₁) s :=
        state20Pos.hasFDerivAt.comp_hasDerivWithinAt s (hz_ode s hs)
      simpa [geodesicFrameSpray20, U] using h1
    have hU_d : ∀ μ : Fin 4,
        HasDerivWithinAt (fun τ => U τ μ)
          (- ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 p μ α β * U s α * U s β) (Icc 0 s₁) s := by
      intro μ
      have h1 : HasDerivWithinAt (fun τ => state20FrameComp 0 μ (z τ))
          (state20FrameComp 0 μ (geodesicFrameSpray20 g4 (z s))) (Icc 0 s₁) s :=
        (state20FrameComp 0 μ).hasFDerivAt.comp_hasDerivWithinAt s (hz_ode s hs)
      have hval : state20FrameComp 0 μ (geodesicFrameSpray20 g4 (z s)) =
          - ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 p μ α β * U s α * U s β :=
        state20Frame_mkState20 _ _ 0 μ
      rwa [hval] at h1
    have hT_d : ∀ ν : Fin 4,
        HasDerivWithinAt (fun τ => admObserverVec4 g4 (q τ) ν)
          (∑ α : Fin 4, pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α) (Icc 0 s₁) s := by
      intro ν
      have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
        ((hT_cd ν).of_le (by simp)) hp_adm
      have hcomp : HasDerivWithinAt ((fun r => admObserverVec4 g4 r ν) ∘ q)
          ((fderiv ℝ (fun r => admObserverVec4 g4 r ν) p) (∑ α : Fin 4, U s α • basisE4 α))
          (Icc 0 s₁) s :=
        hdiff.hasFDerivAt.comp_hasDerivWithinAt s hq_d
      have hval : (fderiv ℝ (fun r => admObserverVec4 g4 r ν) p)
            (∑ α : Fin 4, U s α • basisE4 α) =
          ∑ α : Fin 4, pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α := by
        rw [map_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hcomp
    have hg_d : ∀ μ ν : Fin 4,
        HasDerivWithinAt (fun τ => g4 (q τ) μ ν)
          (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) p * U s α) (Icc 0 s₁) s := by
      intro μ ν
      have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
        ((hg4_cd μ ν).of_le (by simp)) hp_adm
      have hcomp : HasDerivWithinAt ((fun r => g4 r μ ν) ∘ q)
          ((fderiv ℝ (fun r => g4 r μ ν) p) (∑ α : Fin 4, U s α • basisE4 α))
          (Icc 0 s₁) s :=
        hdiff.hasFDerivAt.comp_hasDerivWithinAt s hq_d
      have hval : (fderiv ℝ (fun r => g4 r μ ν) p) (∑ α : Fin 4, U s α • basisE4 α) =
          ∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) p * U s α := by
        rw [map_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hcomp
    have hb_eq_sum : b_U = fun τ =>
        - ∑ μ : Fin 4, ∑ ν : Fin 4, g4 (q τ) μ ν * U τ μ * admObserverVec4 g4 (q τ) ν := by
      ext τ; simp [b_U, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]
    let b' : ℝ := - ∑ μ : Fin 4, ∑ ν : Fin 4,
      g4 p μ ν * U s μ *
        (∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * U s α)
    have hb_hasDeriv : HasDerivWithinAt b_U b' (Icc 0 s₁) s := by
      rw [hb_eq_sum]
      have hd_raw : HasDerivWithinAt
          (fun τ => - ∑ μ : Fin 4, ∑ ν : Fin 4, g4 (q τ) μ ν * U τ μ * admObserverVec4 g4 (q τ) ν)
          (- ∑ μ : Fin 4, ∑ ν : Fin 4,
            (((∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) p * U s α) * U s μ +
              g4 p μ ν * (- ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 p μ α β * U s α * U s β)) *
                admObserverVec4 g4 p ν +
             (g4 p μ ν * U s μ) *
              (∑ α : Fin 4, pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α)))
          (Icc 0 s₁) s := by
        refine HasDerivWithinAt.neg
          (HasDerivWithinAt.fun_sum fun μ _ => HasDerivWithinAt.fun_sum fun ν _ => ?_)
        exact ((hg_d μ ν).mul (hU_d μ)).mul (hT_d ν)
      convert hd_raw using 1
      have hcompat : ∀ α μ ν : Fin 4, pderivE4 α (fun r => g4 r μ ν) p =
          (∑ ρ : Fin 4, g4 p ν ρ * christoffel4 g4 p ρ α μ) +
          (∑ ρ : Fin 4, g4 p μ ρ * christoffel4 g4 p ρ α ν) :=
        fun α μ ν => pderivE4_g4_eq_christoffel4 hU_adm hvac_adm.lorentzian hp_adm α μ ν
      have hsym_p : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ := fun μ ν =>
        congrFun (congrFun (hvac_adm.lorentzian.symm p hp_adm).eq ν) μ
      dsimp [b']
      congr 1
      suffices hdiff0 :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (((∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) p * U s α) * U s μ +
              g4 p μ ν * (- ∑ α : Fin 4, ∑ ρ : Fin 4, christoffel4 g4 p μ α ρ * U s α * U s ρ)) *
                admObserverVec4 g4 p ν +
             (g4 p μ ν * U s μ) *
              (∑ α : Fin 4, pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α))) -
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            g4 p μ ν * U s μ *
              (∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * U s α)) = 0 by
        linarith
      have hstep :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (((∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) p * U s α) * U s μ +
              g4 p μ ν * (- ∑ α : Fin 4, ∑ ρ : Fin 4, christoffel4 g4 p μ α ρ * U s α * U s ρ)) *
                admObserverVec4 g4 p ν +
             (g4 p μ ν * U s μ) *
              (∑ α : Fin 4, pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α))) -
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            g4 p μ ν * U s μ *
              (∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * U s α)) =
          ∑ α : Fin 4, U s α *
            ((∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                g4 p ν ρ * christoffel4 g4 p ρ α μ * U s μ * admObserverVec4 g4 p ν) +
             (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                g4 p μ ρ * christoffel4 g4 p ρ α ν * U s μ * admObserverVec4 g4 p ν) -
             (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν) -
             (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                g4 p μ ν * christoffel4 g4 p ν α ρ * U s μ * admObserverVec4 g4 p ρ)) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib]
        have hinner : ∀ μ ν : Fin 4,
            ((((∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) p * U s α) * U s μ +
              g4 p μ ν * (- ∑ α : Fin 4, ∑ ρ : Fin 4, christoffel4 g4 p μ α ρ * U s α * U s ρ)) *
                admObserverVec4 g4 p ν +
             (g4 p μ ν * U s μ) *
              (∑ α : Fin 4, pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α)) -
            (g4 p μ ν * U s μ *
              (∑ α : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p α ν * U s α))) =
            ∑ α : Fin 4, U s α *
              ((∑ ρ : Fin 4, g4 p ν ρ * christoffel4 g4 p ρ α μ * U s μ * admObserverVec4 g4 p ν) +
               (∑ ρ : Fin 4, g4 p μ ρ * christoffel4 g4 p ρ α ν * U s μ * admObserverVec4 g4 p ν) -
               (∑ ρ : Fin 4, g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν) -
               (∑ ρ : Fin 4, g4 p μ ν * christoffel4 g4 p ν α ρ * U s μ * admObserverVec4 g4 p ρ)) := by
          intro μ ν
          dsimp [covDerivVec4]
          simp_rw [hcompat]
          simp only [add_mul, mul_add, neg_mul, mul_neg, sub_eq_add_neg,
            Finset.sum_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [show (∑ x : Fin 4,
                (g4 p ν x * christoffel4 g4 p x α μ * U s α * U s μ * admObserverVec4 g4 p ν +
                 g4 p μ x * christoffel4 g4 p x α ν * U s α * U s μ * admObserverVec4 g4 p ν +
                 -(g4 p μ ν * (christoffel4 g4 p μ α x * U s α * U s x) * admObserverVec4 g4 p ν))) +
              g4 p μ ν * U s μ * (pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α) +
              -(g4 p μ ν * U s μ * (pderivE4 α (fun r => admObserverVec4 g4 r ν) p * U s α) +
                ∑ i : Fin 4, g4 p μ ν * U s μ * (christoffel4 g4 p ν α i * admObserverVec4 g4 p i * U s α)) =
              (∑ x : Fin 4,
                (g4 p ν x * christoffel4 g4 p x α μ * U s α * U s μ * admObserverVec4 g4 p ν +
                 g4 p μ x * christoffel4 g4 p x α ν * U s α * U s μ * admObserverVec4 g4 p ν +
                 -(g4 p μ ν * (christoffel4 g4 p μ α x * U s α * U s x) * admObserverVec4 g4 p ν))) +
              -(∑ x : Fin 4, g4 p μ ν * U s μ * (christoffel4 g4 p ν α x * admObserverVec4 g4 p x * U s α)) by
            ring]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ _ => by ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun ν α => U s α * _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [← Finset.mul_sum, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        refine congrArg (U s α * ·) ?_
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
        · exact Finset.sum_comm
        · exact Finset.sum_comm
        · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
          simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_comm
        · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
          simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_comm
      rw [hstep]
      refine Finset.sum_eq_zero fun α _ => ?_
      suffices h0 : ((∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p ν ρ * christoffel4 g4 p ρ α μ * U s μ * admObserverVec4 g4 p ν) +
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p μ ρ * christoffel4 g4 p ρ α ν * U s μ * admObserverVec4 g4 p ν) -
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν) -
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p μ ν * christoffel4 g4 p ν α ρ * U s μ * admObserverVec4 g4 p ρ)) = 0 by
        rw [h0, mul_zero]
      have hc1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p ν ρ * christoffel4 g4 p ρ α μ * U s μ * admObserverVec4 g4 p ν) := by
        calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν)
            = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
                g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                g4 p μ ν * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν :=
              Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
                g4 p ν μ * christoffel4 g4 p μ α ρ * U s ρ * admObserverVec4 g4 p ν := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
              rw [hsym_p μ ν]
      have hc2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p μ ν * christoffel4 g4 p ν α ρ * U s μ * admObserverVec4 g4 p ρ) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            g4 p μ ρ * christoffel4 g4 p ρ α ν * U s μ * admObserverVec4 g4 p ν) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hc1, hc2]; ring
    refine ⟨b', hb_hasDeriv, ?_⟩
    have hb'_le1 : b' ≤ 2 * (b_U s) ^ 2 * observerDeformationNorm4 g4 p :=
      le_trans (le_abs_self b')
        (abs_observer_pairing_covDeriv_le hvac_adm.lorentzian hp_adm
          (hpt_adm p hp_adm).2.1 (hunit_all s hs) (hbU_ge1 s hs))
    have hH_ge : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ (p 0) := by
      unfold windowDeformationMax4
      have hmem_cb : spatialPart4 p ∈ Metric.closedBall (0 : Vec3) (- p 0) := by
        simpa [Metric.mem_closedBall] using hp_cone.2.2
      have hc_slice : ContinuousOn
          (fun x : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 (p 0) x))
          (Metric.closedBall (0 : Vec3) (- p 0)) :=
        hdef_cont.comp (continuous_mkSpacetimePt4_slice (p 0)).continuousOn fun x hx =>
          hcone_sub ⟨by simpa using hp_cone.1, by simpa using hp_cone.2.1,
            by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hx⟩
      have hbdd : BddAbove ((fun x : Vec3 =>
          observerDeformationNorm4 g4 (mkSpacetimePt4 (p 0) x)) ''
            Metric.closedBall (0 : Vec3) (- p 0)) :=
        ((isCompact_closedBall (0 : Vec3) (- p 0)).image_of_continuousOn hc_slice).bddAbove
      have hp_eta : mkSpacetimePt4 (p 0) (spatialPart4 p) = p := mkSpacetimePt4_eta p
      rw [← hp_eta]
      exact le_csSup hbdd ⟨spatialPart4 p, hmem_cb, rfl⟩
    have hn_pos : 0 < admLapse4 g4 p := (hpt_adm p hp_adm).1
    have hn_le : admLapse4 g4 p ≤ Λ := (W.lapse_bounds p hp_cone).2.2
    have hH_nn : 0 ≤ windowDeformationMax4 dev Φ (p 0) :=
      le_trans (Real.sqrt_nonneg _) hH_ge
    calc b'
        ≤ 2 * (b_U s) ^ 2 * observerDeformationNorm4 g4 p := hb'_le1
      _ ≤ 2 * (b_U s) ^ 2 * windowDeformationMax4 dev Φ (p 0) :=
          mul_le_mul_of_nonneg_left hH_ge (by positivity)
      _ = 2 * admLapse4 g4 p * windowDeformationMax4 dev Φ (p 0) *
            (b_U s / admLapse4 g4 p) * b_U s := by
          field_simp [hn_pos.ne']
      _ ≤ 2 * Λ * windowDeformationMax4 dev Φ (p 0) *
            (b_U s / admLapse4 g4 p) * b_U s := by
          have hb_pos := hbU_pos s hs
          have hfac_nn : 0 ≤ windowDeformationMax4 dev Φ (p 0) * (b_U s / admLapse4 g4 p) * b_U s :=
            mul_nonneg (mul_nonneg hH_nn (div_nonneg hb_pos.le hn_pos.le)) hb_pos.le
          nlinarith
  have hq0_mono : MonotoneOn (fun τ => (q τ) 0) (Icc 0 s₁) := by
    have hq0_cont : ContinuousOn (fun τ => (q τ) 0) (Icc 0 s₁) :=
      ((coordCLM4 0).comp state20Pos).continuous.comp_continuousOn hz_cont
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₁) hq0_cont
      (fun τ hτ => (hq0_deriv τ (interior_subset hτ)).mono interior_subset) ?_
    intro τ hτ
    have hc := interior_subset hτ
    exact div_nonneg (hbU_pos τ hc).le (hpt_adm (q τ) (hz_adm τ hc)).1.le
  have hq0_s₁_lt : (q s₁) 0 < 0 := (hz_cone s₁ ⟨hs₁, le_rfl⟩).2.1
  let r_min : ℝ := - (q s₁) 0
  have hr_pos : 0 < r_min := neg_pos.mpr hq0_s₁_lt
  have hr_le : r_min ≤ R := by
    have h1 := (hz_cone s₁ ⟨hs₁, le_rfl⟩).1; dsimp [r_min]; linarith
  obtain ⟨hH_cont_strip, _, _⟩ := continuousOn_windowDeformationMax4 dev W hr_pos hr_le
  have hRr : -R ≤ -r_min := by linarith
  let clampT : ℝ → ℝ := fun t => max (-R) (min t (-r_min))
  have hclamp_cont : Continuous clampT :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ t, clampT t ∈ Icc (-R) (-r_min) := fun t =>
    ⟨le_max_left _ _, max_le hRr (min_le_right _ _)⟩
  have hclamp_id : ∀ t ∈ Icc (-R) (-r_min), clampT t = t := fun t ht => by
    dsimp [clampT]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let H_ext : ℝ → ℝ := fun t => windowDeformationMax4 dev Φ (clampT t)
  have hH_ext_cont : Continuous H_ext := hH_cont_strip.comp_continuous hclamp_cont hclamp_mem
  let Φ_H : ℝ → ℝ := fun t => ∫ u in (-a)..t, H_ext u
  have hΦ_H_deriv : ∀ t : ℝ, HasDerivAt Φ_H (H_ext t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hH_ext_cont.intervalIntegrable (μ := volume) (-a) t)
      (hH_ext_cont.stronglyMeasurableAtFilter volume (nhds t))
      hH_ext_cont.continuousAt
  have hq0_in_strip : ∀ τ ∈ Icc 0 s₁, (q τ) 0 ∈ Icc (-R) (-r_min) := fun τ hτ =>
    ⟨(hz_cone τ hτ).1, by have hm := hq0_mono hτ ⟨hs₁, le_rfl⟩ hτ.2; dsimp [r_min]; linarith⟩
  let F_damp : ℝ → ℝ := fun τ => b_U τ * Real.exp (- (2 * Λ * Φ_H ((q τ) 0)))
  have hF_deriv : ∀ τ ∈ Icc 0 s₁,
      ∃ f' : ℝ, HasDerivWithinAt F_damp f' (Icc 0 s₁) τ ∧ f' ≤ 0 := by
    intro τ hτ
    obtain ⟨b', hb'_d, hb'_le⟩ := hbU_deriv_le τ hτ
    have hΦ_q_d : HasDerivWithinAt (fun r => Φ_H ((q r) 0))
        (H_ext ((q τ) 0) * (b_U τ / admLapse4 g4 (q τ))) (Icc 0 s₁) τ := by
      change HasDerivWithinAt (Φ_H ∘ fun r => (q r) 0)
        (H_ext ((q τ) 0) * (b_U τ / admLapse4 g4 (q τ))) (Icc 0 s₁) τ
      exact (hΦ_H_deriv ((q τ) 0)).comp_hasDerivWithinAt τ (hq0_deriv τ hτ)
    have hexp_d : HasDerivWithinAt (fun r => Real.exp (- (2 * Λ * Φ_H ((q r) 0))))
        (Real.exp (- (2 * Λ * Φ_H ((q τ) 0))) *
          (- (2 * Λ * (H_ext ((q τ) 0) * (b_U τ / admLapse4 g4 (q τ))))))
        (Icc 0 s₁) τ :=
      ((hΦ_q_d.const_mul (2 * Λ)).neg).exp
    have hprod_d := hb'_d.mul hexp_d
    refine ⟨_, hprod_d, ?_⟩
    have hH_eq : H_ext ((q τ) 0) = windowDeformationMax4 dev Φ ((q τ) 0) := by
      dsimp [H_ext]; rw [hclamp_id ((q τ) 0) (hq0_in_strip τ hτ)]
    rw [hH_eq]
    have hexp_pos : 0 < Real.exp (- (2 * Λ * Φ_H ((q τ) 0))) := Real.exp_pos _
    have hfactor :
        b' * Real.exp (- (2 * Λ * Φ_H ((q τ) 0))) +
          b_U τ * (Real.exp (- (2 * Λ * Φ_H ((q τ) 0))) *
            (- (2 * Λ * (windowDeformationMax4 dev Φ ((q τ) 0) * (b_U τ / admLapse4 g4 (q τ)))))) =
        Real.exp (- (2 * Λ * Φ_H ((q τ) 0))) *
          (b' - 2 * Λ * windowDeformationMax4 dev Φ ((q τ) 0) *
            (b_U τ / admLapse4 g4 (q τ)) * b_U τ) := by ring
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (sub_nonpos.mpr hb'_le)
  have hF_cont : ContinuousOn F_damp (Icc 0 s₁) := fun τ hτ => by
    obtain ⟨_, hd, _⟩ := hF_deriv τ hτ; exact hd.continuousWithinAt
  have hF_anti : AntitoneOn F_damp (Icc 0 s₁) := by
    choose f'_fn hf'_d hf'_le using fun (τ : Icc 0 s₁) => hF_deriv τ.1 τ.2
    let f'_ext : ℝ → ℝ := fun τ => if h : τ ∈ Icc 0 s₁ then f'_fn ⟨τ, h⟩ else 0
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f'_ext) (convex_Icc 0 s₁) hF_cont
      (fun τ hτ => by
        have hc := interior_subset hτ
        dsimp [f'_ext]; rw [dite_eq_left_of_eq_true (eq_true hc)]
        exact (hf'_d ⟨τ, hc⟩).mono interior_subset)
      (fun τ hτ => by
        have hc := interior_subset hτ
        dsimp [f'_ext]; rw [dite_eq_left_of_eq_true (eq_true hc)]
        exact hf'_le ⟨τ, hc⟩)
  intro s hs
  refine ⟨hunit_all s hs, hbU_eq s hs, hbU_ge1 s hs, hU0_ge s hs, hq0_deriv s hs, ?_⟩
  have hF_le : F_damp s ≤ F_damp 0 := hF_anti ⟨le_rfl, hs₁⟩ hs hs.1
  have hF0 : F_damp 0 = 1 := by
    dsimp [F_damp, Φ_H, q]
    rw [hb0, hz0_pos, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [hF0] at hF_le
  have hΦ_eq : Φ_H ((q s) 0) = ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t := by
    dsimp [Φ_H]
    have ha_le_qs : -a ≤ (q s) 0 := by rw [← hz0_pos]; exact hq0_mono ⟨le_rfl, hs₁⟩ hs hs.1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha_le_qs] at ht
    have ht_in : t ∈ Icc (-R) (-r_min) :=
      ⟨le_trans (by linarith) ht.1, le_trans ht.2 (hq0_in_strip s hs).2⟩
    dsimp [H_ext]; rw [hclamp_id t ht_in]
  dsimp [F_damp] at hF_le
  rw [hΦ_eq] at hF_le
  calc b_U s
      = (b_U s * Real.exp (- (2 * Λ * ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t))) *
          Real.exp (2 * Λ * ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (2 * Λ * ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t) :=
          mul_le_mul_of_nonneg_right hF_le (Real.exp_pos _).le
    _ = Real.exp (2 * Λ * ∫ t in (-a)..((q s) 0), windowDeformationMax4 dev Φ t) := one_mul _

/-! ### 2A. Smooth Initial Normal Frame, Orthonormal Frame Bounds, and Canonical Geodesic Patch -/

/-- Symmetry of mixed time-and-space derivatives `∂_s (∂_v f) = ∂_v (∂_s f)` on an open subset
`O ⊆ ℝ × Vec3` for any `C²` map `f : ℝ × Vec3 → F`. -/
lemma mixed_deriv_s_y3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set (ℝ × Vec3)} (hO : IsOpen O) {f : ℝ × Vec3 → F}
    (hf : ContDiffOn ℝ 2 f O) {s : ℝ} {y v : Vec3} (hsy : (s, y) ∈ O) :
    HasDerivAt (fun τ => fderiv ℝ (fun z => f (τ, z)) y v)
      (fderiv ℝ (fun z => deriv (fun τ => f (τ, z)) s) y v) s := by
  have hf_at : ContDiffAt ℝ 2 f (s, y) := hf.contDiffAt (hO.mem_nhds hsy)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ f) (s, y) :=
    (hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ f (s, y) :=
    hf_at.isSymmSndFDerivAt (by simp)
  let ev_y : ((ℝ × Vec3) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F ((0 : ℝ), v)
  let ev_s : ((ℝ × Vec3) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : Vec3))
  have hev_τ : (fun τ : ℝ => fderiv ℝ (fun z => f (τ, z)) y v) =ᶠ[nhds s]
      (fun τ : ℝ => ev_y (fderiv ℝ f (τ, y))) := by
    have hmem : (fun τ : ℝ => (τ, y)) ⁻¹' O ∈ nhds s :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hsy)
    filter_upwards [hmem] with τ hτ
    have hdτ : DifferentiableAt ℝ f (τ, y) :=
      (hf.contDiffAt (hO.mem_nhds hτ)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun z : Vec3 => f (τ, z))
        ((fderiv ℝ f (τ, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) y :=
      hdτ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right τ y)
    simpa [ev_y] using DFunLike.congr_fun hcomp.fderiv v
  have hev_z : (fun z : Vec3 => deriv (fun τ => f (τ, z)) s) =ᶠ[nhds y]
      (fun z : Vec3 => ev_s (fderiv ℝ f (s, z))) := by
    have hmem : (fun z : Vec3 => (s, z)) ⁻¹' O ∈ nhds y :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hsy)
    filter_upwards [hmem] with z hz
    have hdz : DifferentiableAt ℝ f (s, z) :=
      (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun τ : ℝ => f (τ, z)) (fderiv ℝ f (s, z) (1, 0)) s :=
      hdz.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
    simpa [ev_s] using hcomp.deriv
  have hd_τ : HasDerivAt (fun τ : ℝ => ev_y (fderiv ℝ f (τ, y)))
      (fderiv ℝ (fderiv ℝ f) (s, y) (1, 0) (0, v)) s := by
    have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ f (τ, y))
        (fderiv ℝ (fderiv ℝ f) (s, y) (1, 0)) s :=
      hdf_diff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact ev_y.hasFDerivAt.comp_hasDerivAt s h1
  have hfd_z : HasFDerivAt (fun z : Vec3 => ev_s (fderiv ℝ f (s, z)))
      (ev_s.comp ((fderiv ℝ (fderiv ℝ f) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))) y := by
    have h1 : HasFDerivAt (fun z : Vec3 => fderiv ℝ f (s, z))
        ((fderiv ℝ (fderiv ℝ f) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) y :=
      hdf_diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
    exact ev_s.hasFDerivAt.comp y h1
  have hrhs : fderiv ℝ (fun z => deriv (fun τ => f (τ, z)) s) y v =
      fderiv ℝ (fderiv ℝ f) (s, y) (1, 0) (0, v) := by
    have h1 := DFunLike.congr_fun (hfd_z.congr_of_eventuallyEq hev_z).fderiv v
    dsimp [ev_s] at h1
    rw [h1]
    exact (hsym (1, 0) (0, v)).symm
  rw [hrhs]
  exact hd_τ.congr_of_eventuallyEq hev_τ

/-- Bilinear spatial pairing `∑_{i, j} h_{i j} u_i w_j` on `Fin 3 → ℝ`. -/
def spatialInner3 (h : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, h i j * u i * w j

lemma spatialInner3_eq_dotProduct (h : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    spatialInner3 h u w = dotProduct u (h.mulVec w) := by
  simp only [spatialInner3, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma spatialInner3_symm {h : Matrix (Fin 3) (Fin 3) ℝ} (hsym : h.IsSymm) (u w : Fin 3 → ℝ) :
    spatialInner3 h u w = spatialInner3 h w u := by
  dsimp [spatialInner3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : h i j = h j i := congrFun (congrFun hsym.eq j) i
  rw [hij]; ring

/-- Standard coordinate basis vector `e_A` (`A : Fin 3`) in `Fin 3 → ℝ`. -/
def stdBasisFun3 (A : Fin 3) : Fin 3 → ℝ :=
  fun i => if i = A then 1 else 0

/-- First Gram–Schmidt unit vector `u_0(h)` along `e_0`. -/
def gsSpatialUnit0 (h : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => (Real.sqrt (spatialInner3 h (stdBasisFun3 0) (stdBasisFun3 0)))⁻¹ * stdBasisFun3 0 i

/-- Second unnormalized Gram–Schmidt vector `w_1(h) = e_1 - ⟨e_1, u_0⟩_h u_0`. -/
def gsSpatialRaw1 (h : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => stdBasisFun3 1 i - spatialInner3 h (stdBasisFun3 1) (gsSpatialUnit0 h) * gsSpatialUnit0 h i

/-- Second Gram–Schmidt unit vector `u_1(h)`. -/
def gsSpatialUnit1 (h : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => (Real.sqrt (spatialInner3 h (gsSpatialRaw1 h) (gsSpatialRaw1 h)))⁻¹ * gsSpatialRaw1 h i

/-- Third unnormalized Gram–Schmidt vector `w_2(h) = e_2 - ⟨e_2, u_0⟩_h u_0 - ⟨e_2, u_1⟩_h u_1`. -/
def gsSpatialRaw2 (h : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => stdBasisFun3 2 i -
    spatialInner3 h (stdBasisFun3 2) (gsSpatialUnit0 h) * gsSpatialUnit0 h i -
    spatialInner3 h (stdBasisFun3 2) (gsSpatialUnit1 h) * gsSpatialUnit1 h i

/-- Third Gram–Schmidt unit vector `u_2(h)`. -/
def gsSpatialUnit2 (h : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => (Real.sqrt (spatialInner3 h (gsSpatialRaw2 h) (gsSpatialRaw2 h)))⁻¹ * gsSpatialRaw2 h i

/-- Explicit 3-vector `h`-Gram–Schmidt spatial triad `(u_0(h), u_1(h), u_2(h))`. -/
def initSpatialTriad3 (h : Matrix (Fin 3) (Fin 3) ℝ) (A : Fin 3) : Fin 3 → ℝ :=
  if A = 0 then gsSpatialUnit0 h else if A = 1 then gsSpatialUnit1 h else gsSpatialUnit2 h

lemma gsSpatial_raw_pos {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) :
    0 < spatialInner3 h (stdBasisFun3 0) (stdBasisFun3 0) ∧
    0 < spatialInner3 h (gsSpatialRaw1 h) (gsSpatialRaw1 h) ∧
    0 < spatialInner3 h (gsSpatialRaw2 h) (gsSpatialRaw2 h) := by
  have hpos_vec : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < spatialInner3 h v v := by
    intro v hv
    rw [spatialInner3_eq_dotProduct]
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hh).2 hv
    simpa using hp
  refine ⟨hpos_vec _ ?_, hpos_vec _ ?_, hpos_vec _ ?_⟩
  · intro h0; have := congrFun h0 0; simp [stdBasisFun3] at this
  · intro h0; have := congrFun h0 1; simp [gsSpatialRaw1, gsSpatialUnit0, stdBasisFun3] at this
  · intro h0
    have := congrFun h0 2
    simp [gsSpatialRaw2, gsSpatialUnit1, gsSpatialRaw1, gsSpatialUnit0, stdBasisFun3] at this

lemma initSpatialTriad3_orthonormal {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) :
    ∀ A B : Fin 3,
      dotProduct (initSpatialTriad3 h A) (h.mulVec (initSpatialTriad3 h B)) =
        if A = B then 1 else 0 := by
  have hsym : h.IsSymm := by
    have hH := hh.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    exact hH
  obtain ⟨hp0, hp1, hp2⟩ := gsSpatial_raw_pos hh
  have hsmul_l : ∀ (c : ℝ) (u w : Fin 3 → ℝ),
      spatialInner3 h (fun i => c * u i) w = c * spatialInner3 h u w := by
    intro c u w
    dsimp [spatialInner3]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hsmul_r : ∀ (c : ℝ) (u w : Fin 3 → ℝ),
      spatialInner3 h u (fun i => c * w i) = c * spatialInner3 h u w := by
    intro c u w
    rw [spatialInner3_symm hsym, hsmul_l, spatialInner3_symm hsym]
  have hsub_l : ∀ (u v w : Fin 3 → ℝ),
      spatialInner3 h (fun i => u i - v i) w = spatialInner3 h u w - spatialInner3 h v w := by
    intro u v w
    dsimp [spatialInner3]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  have hnorm_unit : ∀ (v : Fin 3 → ℝ), 0 < spatialInner3 h v v →
      spatialInner3 h (fun i => (Real.sqrt (spatialInner3 h v v))⁻¹ * v i)
        (fun i => (Real.sqrt (spatialInner3 h v v))⁻¹ * v i) = 1 := by
    intro v hv
    rw [hsmul_l, hsmul_r]
    have hs_ne : Real.sqrt (spatialInner3 h v v) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq : Real.sqrt (spatialInner3 h v v) * Real.sqrt (spatialInner3 h v v) =
        spatialInner3 h v v := Real.mul_self_sqrt hv.le
    have halg : (Real.sqrt (spatialInner3 h v v))⁻¹ *
          ((Real.sqrt (spatialInner3 h v v))⁻¹ *
            (Real.sqrt (spatialInner3 h v v) * Real.sqrt (spatialInner3 h v v))) =
        ((Real.sqrt (spatialInner3 h v v))⁻¹ * Real.sqrt (spatialInner3 h v v)) *
          ((Real.sqrt (spatialInner3 h v v))⁻¹ * Real.sqrt (spatialInner3 h v v)) := by ring
    rw [hsq] at halg
    rw [halg, inv_mul_cancel₀ hs_ne, mul_one]
  have hu00 : spatialInner3 h (gsSpatialUnit0 h) (gsSpatialUnit0 h) = 1 := hnorm_unit _ hp0
  have hr10 : spatialInner3 h (gsSpatialRaw1 h) (gsSpatialUnit0 h) = 0 := by
    change spatialInner3 h
      (fun i => stdBasisFun3 1 i - spatialInner3 h (stdBasisFun3 1) (gsSpatialUnit0 h) * gsSpatialUnit0 h i)
      (gsSpatialUnit0 h) = 0
    rw [hsub_l, hsmul_l, hu00, mul_one, sub_self]
  have hu10 : spatialInner3 h (gsSpatialUnit1 h) (gsSpatialUnit0 h) = 0 := by
    change spatialInner3 h
      (fun i => (Real.sqrt (spatialInner3 h (gsSpatialRaw1 h) (gsSpatialRaw1 h)))⁻¹ * gsSpatialRaw1 h i)
      (gsSpatialUnit0 h) = 0
    rw [hsmul_l, hr10, mul_zero]
  have hu11 : spatialInner3 h (gsSpatialUnit1 h) (gsSpatialUnit1 h) = 1 := hnorm_unit _ hp1
  have hr20 : spatialInner3 h (gsSpatialRaw2 h) (gsSpatialUnit0 h) = 0 := by
    change spatialInner3 h
      (fun i => (stdBasisFun3 2 i - spatialInner3 h (stdBasisFun3 2) (gsSpatialUnit0 h) * gsSpatialUnit0 h i) -
        spatialInner3 h (stdBasisFun3 2) (gsSpatialUnit1 h) * gsSpatialUnit1 h i)
      (gsSpatialUnit0 h) = 0
    rw [hsub_l, hsub_l, hsmul_l, hsmul_l, hu00, hu10, mul_one, mul_zero, sub_zero, sub_self]
  have hr21 : spatialInner3 h (gsSpatialRaw2 h) (gsSpatialUnit1 h) = 0 := by
    have hu01 : spatialInner3 h (gsSpatialUnit0 h) (gsSpatialUnit1 h) = 0 := by
      rw [spatialInner3_symm hsym]; exact hu10
    change spatialInner3 h
      (fun i => (stdBasisFun3 2 i - spatialInner3 h (stdBasisFun3 2) (gsSpatialUnit0 h) * gsSpatialUnit0 h i) -
        spatialInner3 h (stdBasisFun3 2) (gsSpatialUnit1 h) * gsSpatialUnit1 h i)
      (gsSpatialUnit1 h) = 0
    rw [hsub_l, hsub_l, hsmul_l, hsmul_l, hu01, hu11, mul_zero, sub_zero, mul_one, sub_self]
  have hu20 : spatialInner3 h (gsSpatialUnit2 h) (gsSpatialUnit0 h) = 0 := by
    change spatialInner3 h
      (fun i => (Real.sqrt (spatialInner3 h (gsSpatialRaw2 h) (gsSpatialRaw2 h)))⁻¹ * gsSpatialRaw2 h i)
      (gsSpatialUnit0 h) = 0
    rw [hsmul_l, hr20, mul_zero]
  have hu21 : spatialInner3 h (gsSpatialUnit2 h) (gsSpatialUnit1 h) = 0 := by
    change spatialInner3 h
      (fun i => (Real.sqrt (spatialInner3 h (gsSpatialRaw2 h) (gsSpatialRaw2 h)))⁻¹ * gsSpatialRaw2 h i)
      (gsSpatialUnit1 h) = 0
    rw [hsmul_l, hr21, mul_zero]
  have hu22 : spatialInner3 h (gsSpatialUnit2 h) (gsSpatialUnit2 h) = 1 := hnorm_unit _ hp2
  intro A B
  rw [← spatialInner3_eq_dotProduct]
  fin_cases A <;> fin_cases B <;> dsimp [initSpatialTriad3]
  · simpa using hu00
  · rw [spatialInner3_symm hsym]; simpa using hu10
  · rw [spatialInner3_symm hsym]; simpa using hu20
  · simpa using hu10
  · simpa using hu11
  · rw [spatialInner3_symm hsym]; simpa using hu21
  · simpa using hu20
  · simpa using hu21
  · simpa using hu22

lemma contDiffOn_initSpatialTriad3 {U : Set SpacetimePt4}
    {h : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => h p i j) U)
    (hh_pos : ∀ p ∈ U, (h p).PosDef) :
    ∀ A i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => initSpatialTriad3 (h p) A i) U := by
  have hinner_cd : ∀ {u w : SpacetimePt4 → Fin 3 → ℝ},
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => u p i) U) →
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => w p i) U) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => spatialInner3 (h p) (u p) (w p)) U := by
    intro u w hu hw
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((hh_cd i j).mul (hu i)).mul (hw j)
  have hinv_sqrt_cd : ∀ {f : SpacetimePt4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U → (∀ p ∈ U, 0 < f p) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (Real.sqrt (f p))⁻¹) U := by
    intro f hf hpos p hp
    have hfat : ContDiffWithinAt ℝ (⊤ : ℕ∞) f U p := hf p hp
    exact (hfat.sqrt (hpos p hp).ne').inv (Real.sqrt_pos.mpr (hpos p hp)).ne'
  have hb_cd : ∀ B i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : SpacetimePt4 => stdBasisFun3 B i) U :=
    fun _ _ => contDiffOn_const
  have hu0_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => gsSpatialUnit0 (h p) i) U := by
    intro i
    exact (hinv_sqrt_cd (hinner_cd (hb_cd 0) (hb_cd 0))
      (fun p hp => (gsSpatial_raw_pos (hh_pos p hp)).1)).mul (hb_cd 0 i)
  have hr1_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => gsSpatialRaw1 (h p) i) U :=
    fun i => (hb_cd 1 i).sub ((hinner_cd (hb_cd 1) hu0_cd).mul (hu0_cd i))
  have hu1_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => gsSpatialUnit1 (h p) i) U :=
    fun i => (hinv_sqrt_cd (hinner_cd hr1_cd hr1_cd)
      (fun p hp => (gsSpatial_raw_pos (hh_pos p hp)).2.1)).mul (hr1_cd i)
  have hr2_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => gsSpatialRaw2 (h p) i) U :=
    fun i => ((hb_cd 2 i).sub ((hinner_cd (hb_cd 2) hu0_cd).mul (hu0_cd i))).sub
      ((hinner_cd (hb_cd 2) hu1_cd).mul (hu1_cd i))
  have hu2_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => gsSpatialUnit2 (h p) i) U :=
    fun i => (hinv_sqrt_cd (hinner_cd hr2_cd hr2_cd)
      (fun p hp => (gsSpatial_raw_pos (hh_pos p hp)).2.2)).mul (hr2_cd i)
  intro A i
  fin_cases A <;> dsimp [initSpatialTriad3]
  · simpa using hu0_cd i
  · simpa using hu1_cd i
  · simpa using hu2_cd i

/-- Embed a 3D spatial vector `u : Fin 3 → ℝ` as `(0, u_0, u_1, u_2) : Fin 4 → ℝ`. -/
def spatialEmbed4 (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  fun μ => if h : μ = 0 then 0 else u ⟨μ.val - 1, by omega⟩

@[simp]
lemma spatialEmbed4_zero (u : Fin 3 → ℝ) : spatialEmbed4 u 0 = 0 := rfl

@[simp]
lemma spatialEmbed4_spatialIdx4 (u : Fin 3 → ℝ) (i : Fin 3) :
    spatialEmbed4 u (spatialIdx4 i) = u i := by
  simp [spatialEmbed4, spatialIdx4]

/-- Smooth initial Lorentzian `g4`-orthonormal frame `(T(p), e_1(p), e_2(p), e_3(p))` adapted to
the constant-`t` slice (`e_0 = T`, `e_{A+1}^0 = 0`). -/
def initLorentzFrame4 (g4 : Sym2Field4) (p : SpacetimePt4) (a : Fin 4) : Fin 4 → ℝ :=
  if h : a = 0 then admObserverVec4 g4 p
  else spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) ⟨a.val - 1, by omega⟩)

@[simp]
lemma initLorentzFrame4_zero (g4 : Sym2Field4) (p : SpacetimePt4) :
    initLorentzFrame4 g4 p 0 = admObserverVec4 g4 p := rfl

@[simp]
lemma initLorentzFrame4_spatialIdx4 (g4 : Sym2Field4) (p : SpacetimePt4) (A : Fin 3) :
    initLorentzFrame4 g4 p (spatialIdx4 A) =
      spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) A) := by
  simp [initLorentzFrame4, spatialIdx4]

lemma initLorentzFrame4_orthonormal {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {p : SpacetimePt4} (hp : p ∈ windowAdmOpen4 W) (a b : Fin 4) :
    let g4 := dev.pullbackMetric Φ
    dotProduct (initLorentzFrame4 g4 p a) ((g4 p).mulVec (initLorentzFrame4 g4 p b)) =
      minkowskiMetric4 p a b := by
  intro g4
  obtain ⟨_, _, hvac, _, _, _, hpt⟩ := windowAdmOpen4_props dev W
  have hsym : (g4 p).IsSymm := hvac.lorentzian.symm p hp
  have hsym_entry : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ := fun μ ν =>
    congrFun (congrFun hsym.eq ν) μ
  have hh_pos : (admSpatialBlock4 g4 p).PosDef := hp.2
  obtain ⟨hn_pos, hT_unit, _⟩ := hpt p hp
  obtain ⟨hcov, _⟩ := admObserverCovec4_eq_and_unit g4 p hsym hh_pos hn_pos
  have hsp_T : ∀ u : Fin 3 → ℝ,
      dotProduct (spatialEmbed4 u) ((g4 p).mulVec (admObserverVec4 g4 p)) = 0 := by
    intro u
    change dotProduct (spatialEmbed4 u) (admObserverCovec4 g4 p) = 0
    simp only [dotProduct, Fin.sum_univ_four, hcov]
    simp [spatialEmbed4]
  have hT_sp : ∀ u : Fin 3 → ℝ,
      dotProduct (admObserverVec4 g4 p) ((g4 p).mulVec (spatialEmbed4 u)) = 0 := by
    intro u
    have h1 : dotProduct (admObserverVec4 g4 p) ((g4 p).mulVec (spatialEmbed4 u)) =
        dotProduct (spatialEmbed4 u) ((g4 p).mulVec (admObserverVec4 g4 p)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hsym_entry μ ν]; ring
    rw [h1, hsp_T]
  have hsp_sp : ∀ u w : Fin 3 → ℝ,
      dotProduct (spatialEmbed4 u) ((g4 p).mulVec (spatialEmbed4 w)) =
        dotProduct u ((admSpatialBlock4 g4 p).mulVec w) := by
    intro u w
    have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three,
      hs1, hs2, hs3, spatialEmbed4_zero, spatialEmbed4_spatialIdx4, admSpatialBlock4,
      Matrix.of_apply]
    ring
  have horth3 := initSpatialTriad3_orthonormal hh_pos
  have hf1 : initLorentzFrame4 g4 p 1 =
      spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) 0) :=
    initLorentzFrame4_spatialIdx4 g4 p 0
  have hf2 : initLorentzFrame4 g4 p 2 =
      spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) 1) :=
    initLorentzFrame4_spatialIdx4 g4 p 1
  have hf3 : initLorentzFrame4 g4 p 3 =
      spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) 2) :=
    initLorentzFrame4_spatialIdx4 g4 p 2
  fin_cases a <;> fin_cases b <;> dsimp
  · simpa [minkowskiMetric4] using hT_unit
  · rw [hf1, hT_sp]; simp [minkowskiMetric4]
  · rw [hf2, hT_sp]; simp [minkowskiMetric4]
  · rw [hf3, hT_sp]; simp [minkowskiMetric4]
  · rw [hf1, hsp_T]; simp [minkowskiMetric4]
  · rw [hf1, hsp_sp, horth3 0 0]; simp [minkowskiMetric4]
  · rw [hf1, hf2, hsp_sp, horth3 0 1]; simp [minkowskiMetric4]
  · rw [hf1, hf3, hsp_sp, horth3 0 2]; simp [minkowskiMetric4]
  · rw [hf2, hsp_T]; simp [minkowskiMetric4]
  · rw [hf2, hf1, hsp_sp, horth3 1 0]; simp [minkowskiMetric4]
  · rw [hf2, hsp_sp, horth3 1 1]; simp [minkowskiMetric4]
  · rw [hf2, hf3, hsp_sp, horth3 1 2]; simp [minkowskiMetric4]
  · rw [hf3, hsp_T]; simp [minkowskiMetric4]
  · rw [hf3, hf1, hsp_sp, horth3 2 0]; simp [minkowskiMetric4]
  · rw [hf3, hf2, hsp_sp, horth3 2 1]; simp [minkowskiMetric4]
  · rw [hf3, hsp_sp, horth3 2 2]; simp [minkowskiMetric4]

lemma contDiffOn_initLorentzFrame4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    let g4 := dev.pullbackMetric Φ
    ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => initLorentzFrame4 g4 p a μ) (windowAdmOpen4 W) := by
  intro g4 a μ
  obtain ⟨_, _, _, hg4_cd, hT_cd, _, _⟩ := windowAdmOpen4_props dev W
  have hh_cd : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admSpatialBlock4 g4 p i j) (windowAdmOpen4 W) :=
    fun i j => hg4_cd (spatialIdx4 i) (spatialIdx4 j)
  have htriad_cd := contDiffOn_initSpatialTriad3 hh_cd (fun _ hp => hp.2)
  by_cases ha : a = 0
  · subst ha; simpa [initLorentzFrame4] using hT_cd μ
  · have h1 : (fun p => initLorentzFrame4 g4 p a μ) =
        fun p => spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) ⟨a.val - 1, by omega⟩) μ := by
      ext p; simp [initLorentzFrame4, ha]
    rw [h1]
    by_cases hμ : μ = 0
    · subst hμ; simpa [spatialEmbed4] using (contDiffOn_const (c := (0 : ℝ)))
    · have h2 : (fun p =>
          spatialEmbed4 (initSpatialTriad3 (admSpatialBlock4 g4 p) ⟨a.val - 1, by omega⟩) μ) =
          fun p => initSpatialTriad3 (admSpatialBlock4 g4 p) ⟨a.val - 1, by omega⟩
            ⟨μ.val - 1, by omega⟩ := by
        ext p; simp [spatialEmbed4, hμ]
      rw [h2]
      exact htriad_cd ⟨a.val - 1, by omega⟩ ⟨μ.val - 1, by omega⟩

/-- Initial 20D state `(q_0(y), T(q_0(y)), e_1(q_0(y)), e_2(q_0(y)), e_3(q_0(y)))` on the late
anchor slice `t = -a` (`q_0(y) = (-a, y)`). -/
def initState20 (g4 : Sym2Field4) (a : ℝ) (y : Vec3) : State20 :=
  mkState20 (mkSpacetimePt4 (-a) y) (initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y))

lemma contDiffOn_initState20 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (a : ℝ) :
    let g4 := dev.pullbackMetric Φ
    ContDiffOn ℝ (⊤ : ℕ∞) (initState20 g4 a)
      {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W} := by
  intro g4
  let Y_adm : Set Vec3 := {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
  have hmk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (mkSpacetimePt4 (-a)) Y_adm :=
    (contDiff_mkSpacetimePt4_slice (-a)).contDiffOn
  have hfr_cd := contDiffOn_initLorentzFrame4 dev W
  have hrw : initState20 g4 a = fun y : Vec3 =>
      (∑ μ : Fin 4, (coordCLM4 μ (mkSpacetimePt4 (-a) y)) • basisState20 ⟨μ.val, by omega⟩) +
      ∑ b : Fin 4, ∑ μ : Fin 4,
        initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y) b μ • basisState20 (frameIdx20 b μ) := rfl
  rw [hrw]
  refine (ContDiffOn.sum fun μ _ =>
      (((coordCLM4 μ).contDiff.comp_contDiffOn hmk_cd).smul contDiffOn_const)).add
    (ContDiffOn.sum fun b _ => ContDiffOn.sum fun μ _ => ?_)
  exact ((hfr_cd b μ).comp hmk_cd (fun _ hy => hy)).smul contDiffOn_const

lemma matrix4_quad_mul_eq (A B : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    dotProduct (A.mulVec x) (B.mulVec (A.mulVec y)) =
      dotProduct x ((Aᵀ * B * A).mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]
  ring

/-- Algebraic and tensor-norm properties of ANY `g4 p`-orthonormal Lorentzian frame
`frame : Fin 4 → Fin 4 → ℝ` (`g4(e_a, e_b) = η_{a b}`, `U := e_0`) at `p ∈ U_dom`:
1. `Fᵀ * g4 p * F = η`, `IsUnit F.det`, `F * Fᵀ = G_U⁻¹`, and `Fᵀ * G_U * F = 1`;
2. Every vector `X : Fin 4 → ℝ` expands as
   `X = (-g4(X, U)) • U + ∑ A : Fin 3, g4(X, e_{A+1}) • e_{A+1}` with
   `Xᵀ G_U X = (-g4(X, U))² + ∑ A : Fin 3, g4(X, e_{A+1})²`;
3. Every `(0, r)` tensor `A : GenTensorVal4 r` satisfies
   `genObserverNormSq4 g4 p U A = ∑ K : Fin r → Fin 4, (genFrameTransform4 (fun μ a => frame a μ) A K)²`. -/
lemma lorentzOrthonormalFrame_props {g4 : Sym2Field4} {U_dom : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U_dom) {p : SpacetimePt4} (hp : p ∈ U_dom)
    {frame : Fin 4 → Fin 4 → ℝ}
    (horth : ∀ a b : Fin 4,
      dotProduct (frame a) ((g4 p).mulVec (frame b)) = minkowskiMetric4 p a b) :
    let U := frame 0
    let F : Matrix (Fin 4) (Fin 4) ℝ := fun μ a => frame a μ
    Fᵀ * g4 p * F = minkowskiMetric4 p ∧
    IsUnit F.det ∧
    F * Fᵀ = unitObserverInv4 g4 p U ∧
    Fᵀ * unitObserverMetric4 g4 p U * F = 1 ∧
    (∀ X : Fin 4 → ℝ, ∀ μ : Fin 4,
      X μ = (- dotProduct X ((g4 p).mulVec U)) * U μ +
        ∑ A : Fin 3, (dotProduct X ((g4 p).mulVec (frame (spatialIdx4 A)))) *
          frame (spatialIdx4 A) μ) ∧
    (∀ X : Fin 4 → ℝ,
      dotProduct X ((unitObserverMetric4 g4 p U).mulVec X) =
        (- dotProduct X ((g4 p).mulVec U)) ^ 2 +
          ∑ A : Fin 3, (dotProduct X ((g4 p).mulVec (frame (spatialIdx4 A)))) ^ 2) ∧
    (∀ {r : ℕ} (A : GenTensorVal4 r),
      genObserverNormSq4 g4 p U A =
        ∑ K : Fin r → Fin 4, (genFrameTransform4 (fun μ a => frame a μ) A K) ^ 2) := by
  intro U F
  have hsym : (g4 p).IsSymm := hlor.symm p hp
  have hsym_entry : ∀ α β : Fin 4, g4 p α β = g4 p β α := fun α β =>
    congrFun (congrFun hsym.eq β) α
  have hg_det : IsUnit (g4 p).det := isUnit_det_of_lorentzian hlor hp
  have hFtgF : Fᵀ * g4 p * F = minkowskiMetric4 p := by
    ext a b
    have h1 : (Fᵀ * g4 p * F) a b = dotProduct (frame a) ((g4 p).mulVec (frame b)) := by
      change ∑ ν : Fin 4, (∑ μ : Fin 4, frame a μ * g4 p μ ν) * frame b ν =
        ∑ μ : Fin 4, frame a μ * ∑ ν : Fin 4, g4 p μ ν * frame b ν
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [h1, horth a b]
  let η : Matrix (Fin 4) (Fin 4) ℝ := minkowskiMetric4 p
  have hη_sq : η * η = 1 := by
    dsimp [η, minkowskiMetric4]
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp
    · simp [hab]
  have hη_det : η.det = -1 := by
    dsimp [η, minkowskiMetric4]
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  have hF_det : IsUnit F.det := by
    have hd := congrArg Matrix.det hFtgF
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hη_det] at hd
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul, zero_mul] at hd
    norm_num at hd
  have hFinvF : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF_det
  have hFt_inv : (Fᵀ)⁻¹ * Fᵀ = 1 := by
    have hFt_det : IsUnit Fᵀ.det := by rwa [Matrix.det_transpose]
    exact Matrix.nonsing_inv_mul Fᵀ hFt_det
  have hFtgF' : Fᵀ * g4 p * F = η := hFtgF
  have hginv_eq : (g4 p)⁻¹ = F * η * Fᵀ := by
    have hmul : g4 p * (F * η * Fᵀ) = 1 := by
      calc g4 p * (F * η * Fᵀ)
          = ((Fᵀ)⁻¹ * Fᵀ) * g4 p * F * η * Fᵀ := by
              rw [hFt_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (Fᵀ)⁻¹ * (Fᵀ * g4 p * F) * η * Fᵀ := by simp only [Matrix.mul_assoc]
        _ = (Fᵀ)⁻¹ * (η * η) * Fᵀ := by rw [hFtgF']; simp only [Matrix.mul_assoc]
        _ = (Fᵀ)⁻¹ * Fᵀ := by rw [hη_sq, Matrix.mul_one]
        _ = 1 := hFt_inv
    calc (g4 p)⁻¹ = (g4 p)⁻¹ * (g4 p * (F * η * Fᵀ)) := by rw [hmul, Matrix.mul_one]
      _ = ((g4 p)⁻¹ * g4 p) * (F * η * Fᵀ) := by simp only [Matrix.mul_assoc]
      _ = F * η * Fᵀ := by rw [Matrix.nonsing_inv_mul (g4 p) hg_det, Matrix.one_mul]
  have hFFt : F * Fᵀ = unitObserverInv4 g4 p U := by
    ext α β
    have hinv_αβ : (g4 p)⁻¹ α β =
        -(F α 0 * F β 0) + F α 1 * F β 1 + F α 2 * F β 2 + F α 3 * F β 3 := by
      rw [hginv_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, η, minkowskiMetric4,
        Matrix.diagonal_apply, Fin.sum_univ_four]
      norm_num
    rw [unitObserverInv4, Matrix.of_apply, hinv_αβ, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply]
    dsimp [F, U]
    ring
  have hU_unit : dotProduct U ((g4 p).mulVec U) = -1 := by
    simpa [U, minkowskiMetric4] using horth 0 0
  have hGinv_G : unitObserverInv4 g4 p U * unitObserverMetric4 g4 p U = 1 :=
    (unitObserverMetric4_mul_inv g4 p U hsym hg_det hU_unit).2
  have hFtGF : Fᵀ * unitObserverMetric4 g4 p U * F = 1 := by
    calc Fᵀ * unitObserverMetric4 g4 p U * F
        = (F⁻¹ * F) * Fᵀ * unitObserverMetric4 g4 p U * F := by
            rw [hFinvF, Matrix.one_mul]
      _ = F⁻¹ * ((F * Fᵀ) * unitObserverMetric4 g4 p U) * F := by
            simp only [Matrix.mul_assoc]
      _ = F⁻¹ * F := by rw [hFFt, hGinv_G, Matrix.mul_one]
      _ = 1 := hFinvF
  have hdecomp : ∀ X : Fin 4 → ℝ, ∀ μ : Fin 4,
      X μ = (- dotProduct X ((g4 p).mulVec U)) * U μ +
        ∑ A : Fin 3, (dotProduct X ((g4 p).mulVec (frame (spatialIdx4 A)))) *
          frame (spatialIdx4 A) μ := by
    intro X μ
    have hX_id : X = F.mulVec (η.mulVec (Fᵀ.mulVec ((g4 p).mulVec X))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          ← hginv_eq, Matrix.nonsing_inv_mul (g4 p) hg_det, Matrix.one_mulVec]
    have hFt_gX : Fᵀ.mulVec ((g4 p).mulVec X) = fun a => dotProduct X ((g4 p).mulVec (frame a)) := by
      ext a
      change ∑ β : Fin 4, frame a β * ∑ α : Fin 4, g4 p β α * X α =
        ∑ α : Fin 4, X α * ∑ β : Fin 4, g4 p α β * frame a β
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_entry β α]; ring
    rw [hFt_gX] at hX_id
    have hη_vec : η.mulVec (fun a => dotProduct X ((g4 p).mulVec (frame a))) =
        fun a => (if a = 0 then (-1 : ℝ) else 1) * dotProduct X ((g4 p).mulVec (frame a)) := by
      ext a
      dsimp [η, minkowskiMetric4]
      rw [Matrix.mulVec_diagonal]
    rw [hη_vec] at hX_id
    have hμ := congrFun hX_id μ
    have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
    rw [hμ]
    change ∑ a : Fin 4, frame a μ *
        ((if a = 0 then (-1 : ℝ) else 1) * dotProduct X ((g4 p).mulVec (frame a))) = _
    rw [Fin.sum_univ_four, Fin.sum_univ_three, hs1, hs2, hs3]
    norm_num [U]
    ring
  have hGU_quad : ∀ X : Fin 4 → ℝ,
      dotProduct X ((unitObserverMetric4 g4 p U).mulVec X) =
        (- dotProduct X ((g4 p).mulVec U)) ^ 2 +
          ∑ A : Fin 3, (dotProduct X ((g4 p).mulVec (frame (spatialIdx4 A)))) ^ 2 := by
    intro X
    let c : Fin 4 → ℝ := fun a =>
      if a = 0 then - dotProduct X ((g4 p).mulVec U)
      else dotProduct X ((g4 p).mulVec (frame a))
    have hX_Fc : X = F.mulVec c := by
      ext μ
      rw [hdecomp X μ]
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      change _ = ∑ a : Fin 4, frame a μ * c a
      rw [Fin.sum_univ_four, Fin.sum_univ_three, hs1, hs2, hs3]
      dsimp [c, U]
      norm_num; ring
    have h1 := matrix4_quad_mul_eq F (unitObserverMetric4 g4 p U) c c
    conv_lhs => rw [hX_Fc]
    rw [h1, hFtGF, Matrix.one_mulVec]
    have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
    change ∑ a : Fin 4, c a * c a = _
    rw [Fin.sum_univ_four, Fin.sum_univ_three, hs1, hs2, hs3]
    dsimp [c, U]
    norm_num [sq]; ring
  have htensor : ∀ {r : ℕ} (A : GenTensorVal4 r),
      genObserverNormSq4 g4 p U A =
        ∑ K : Fin r → Fin 4, (genFrameTransform4 (fun μ a => frame a μ) A K) ^ 2 := by
    intro r A
    have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p U α β = ∑ a : Fin 4, F α a * F β a := by
      intro α β
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hFFt.symm α) β
    unfold genObserverNormSq4 genObserverInner4
    rw [genMatrixInner4_eq_frame_sum _ (fun μ a => frame a μ) hH]
    simp_rw [sq]
  exact ⟨hFtgF, hF_det, hFFt, hFtGF, hdecomp, hGU_quad, htensor⟩

/-- **Coordinate, `G_T`, and `G_U` Equivalence Bounds on `shrinkingCone4 R`**:
At any `p ∈ shrinkingCone4 R` (`Λ ≥ 2`) and any `g4 p`-orthonormal Lorentzian frame `frame` with
`U := frame 0` and `0 < b_U` (`b_U := -g4(U, T) ≥ 1`):
1. `(4 * Λ ^ 4)⁻¹ * (∑ μ, (X μ)²) ≤ Xᵀ G_T X ≤ 3 * Λ ^ 3 * (∑ μ, (X μ)²)` for all `X : Fin 4 → ℝ`;
2. `(4 * b_U ^ 2)⁻¹ * (Xᵀ G_T X) ≤ Xᵀ G_U X ≤ 4 * b_U ^ 2 * (Xᵀ G_T X)` for all `X : Fin 4 → ℝ`;
3. `Xᵀ G_U X ≤ 12 * Λ ^ 3 * b_U ^ 2 * (∑ μ, (X μ)²)` and
   `∑ μ, (X μ)² ≤ 16 * Λ ^ 4 * b_U ^ 2 * (Xᵀ G_U X)`;
4. Every frame component satisfies `|frame a μ| ≤ 4 * Λ ^ 2 * b_U`. -/
lemma orthonormal_frame_coord_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {p : SpacetimePt4} (hp : p ∈ shrinkingCone4 R)
    {frame : Fin 4 → Fin 4 → ℝ}
    (horth : ∀ a b : Fin 4,
      dotProduct (frame a) (((dev.pullbackMetric Φ) p).mulVec (frame b)) = minkowskiMetric4 p a b)
    (hb_pos : 0 < - dotProduct (frame 0)
      (((dev.pullbackMetric Φ) p).mulVec (admObserverVec4 (dev.pullbackMetric Φ) p))) :
    let g4 := dev.pullbackMetric Φ
    let U := frame 0
    let T := admObserverVec4 g4 p
    let b_U := - dotProduct U ((g4 p).mulVec T)
    let G_T := unitObserverMetric4 g4 p T
    let G_U := unitObserverMetric4 g4 p U
    (∀ X : Fin 4 → ℝ,
      (∑ μ : Fin 4, (X μ) ^ 2) ≤ 4 * Λ ^ 4 * dotProduct X (G_T.mulVec X) ∧
      dotProduct X (G_T.mulVec X) ≤ 3 * Λ ^ 3 * (∑ μ : Fin 4, (X μ) ^ 2)) ∧
    (∀ X : Fin 4 → ℝ,
      (4 * b_U ^ 2)⁻¹ * dotProduct X (G_T.mulVec X) ≤ dotProduct X (G_U.mulVec X) ∧
      dotProduct X (G_U.mulVec X) ≤ 4 * b_U ^ 2 * dotProduct X (G_T.mulVec X)) ∧
    (∀ X : Fin 4 → ℝ,
      dotProduct X (G_U.mulVec X) ≤ 12 * Λ ^ 3 * b_U ^ 2 * (∑ μ : Fin 4, (X μ) ^ 2) ∧
      (∑ μ : Fin 4, (X μ) ^ 2) ≤ 16 * Λ ^ 4 * b_U ^ 2 * dotProduct X (G_U.mulVec X)) ∧
    (∀ a μ : Fin 4, |frame a μ| ≤ 4 * Λ ^ 2 * b_U) := by
  intro g4 U T b_U G_T G_U
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨_, hcone_sub, hvac, _, _, _, hpt⟩ := windowAdmOpen4_props dev W
  have hp_adm : p ∈ windowAdmOpen4 W := hcone_sub hp
  have hsym : (g4 p).IsSymm := hvac.lorentzian.symm p hp_adm
  have hh_pos : (admSpatialBlock4 g4 p).PosDef := W.spatial_posDef p hp
  obtain ⟨hn_pos, hT_unit, _⟩ := hpt p hp_adm
  obtain ⟨hlsq_nn, hn_low, hn_high⟩ := W.lapse_bounds p hp
  have hcovec := (admObserverCovec4_eq_and_unit g4 p hsym hh_pos hn_pos).1
  have hU_unit : dotProduct U ((g4 p).mulVec U) = -1 := by
    simpa [U, minkowskiMetric4] using horth 0 0
  have hquad_GT : ∀ X : Fin 4 → ℝ,
      dotProduct X (G_T.mulVec X) =
        (admLapse4 g4 p) ^ 2 * (X 0) ^ 2 +
          dotProduct (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i)
            ((admSpatialBlock4 g4 p).mulVec
              (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i)) := by
    intro X
    have hrec := adm_quadForm_eq4 g4 p hsym hh_pos hlsq_nn X
    have hc0 : admObserverCovec4 g4 p 0 = - admLapse4 g4 p := (hcovec 0).trans rfl
    have hc1 : admObserverCovec4 g4 p 1 = 0 := (hcovec 1).trans rfl
    have hc2 : admObserverCovec4 g4 p 2 = 0 := (hcovec 2).trans rfl
    have hc3 : admObserverCovec4 g4 p 3 = 0 := (hcovec 3).trans rfl
    have hexp : dotProduct X (G_T.mulVec X) =
        dotProduct X ((g4 p).mulVec X) + 2 * (admObserverCovec4 g4 p 0 * X 0) ^ 2 := by
      dsimp only [G_T, T]
      unfold unitObserverMetric4 unitObserverCovec4
      change dotProduct X ((Matrix.of fun α β =>
        g4 p α β + 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β).mulVec X) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
        hc1, hc2, hc3]
      ring
    rw [hexp, hrec, hc0]; ring
  have hβ_sq : ∑ i : Fin 3, (admShiftVec4 g4 p i) ^ 2 ≤ Λ ^ 2 := by
    have h1 := W.shift_norm_le p hp
    have h2 : ‖admShiftVec4 g4 p‖ ^ 2 ≤ Λ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hGT_eucl : ∀ X : Fin 4 → ℝ,
      (∑ μ : Fin 4, (X μ) ^ 2) ≤ 4 * Λ ^ 4 * dotProduct X (G_T.mulVec X) ∧
      dotProduct X (G_T.mulVec X) ≤ 3 * Λ ^ 3 * (∑ μ : Fin 4, (X μ) ^ 2) := by
    intro X
    let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i)
    have hw_norm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, (X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]; rfl
    have hsp_bds := W.spatial_metric_bounds p hp w
    have hX_sum4 : ∑ μ : Fin 4, (X μ) ^ 2 = (X 0) ^ 2 + ∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2 := by
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, hs1, hs2, hs3]; ring
    have hmul_β : 2 * (X 0) ^ 2 * (∑ i : Fin 3, (admShiftVec4 g4 p i) ^ 2) ≤
        2 * (X 0) ^ 2 * Λ ^ 2 :=
      mul_le_mul_of_nonneg_left hβ_sq (by positivity)
    have hw_upper : ‖w‖ ^ 2 ≤
        2 * (∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2) + 2 * (X 0) ^ 2 * Λ ^ 2 := by
      rw [hw_norm_sq]
      have hpw : ∀ i : Fin 3,
          (X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i) ^ 2 ≤
            2 * (X (spatialIdx4 i)) ^ 2 + 2 * (X 0) ^ 2 * (admShiftVec4 g4 p i) ^ 2 := fun i => by
        nlinarith [sq_nonneg (X (spatialIdx4 i) - X 0 * admShiftVec4 g4 p i)]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpw i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      linarith
    have hsp_rev : ∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2 ≤
        2 * ‖w‖ ^ 2 + 2 * (X 0) ^ 2 * Λ ^ 2 := by
      rw [hw_norm_sq]
      have hpw : ∀ i : Fin 3,
          (X (spatialIdx4 i)) ^ 2 ≤
            2 * (X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i) ^ 2 +
              2 * (X 0) ^ 2 * (admShiftVec4 g4 p i) ^ 2 := fun i => by
        nlinarith [sq_nonneg ((X (spatialIdx4 i) + X 0 * admShiftVec4 g4 p i) +
          X 0 * admShiftVec4 g4 p i)]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpw i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      linarith
    have hn2_low : (X 0) ^ 2 ≤ Λ ^ 2 * ((admLapse4 g4 p) ^ 2 * (X 0) ^ 2) := by
      have h1 : 1 ≤ Λ * admLapse4 g4 p := (inv_le_iff_one_le_mul₀' hΛ_pos).mp hn_low
      have h2 : 1 ≤ (Λ * admLapse4 g4 p) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (X 0)]
    have hw_low : ‖w‖ ^ 2 ≤ Λ *
        dotProduct (fun i => w i) ((admSpatialBlock4 g4 p).mulVec (fun i => w i)) := by
      have h1 := hsp_bds.1
      have h2 := mul_le_mul_of_nonneg_left h1 hΛ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul] at h2
      exact h2
    have hn2_high : (admLapse4 g4 p) ^ 2 * (X 0) ^ 2 ≤ Λ ^ 2 * (X 0) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn_pos.le hn_high 2) (sq_nonneg _)
    have hΛ2_ge4 : (4 : ℝ) ≤ Λ ^ 2 := by nlinarith
    have hΛ3_ge8 : (8 : ℝ) ≤ Λ ^ 3 := by nlinarith
    constructor
    · rw [hX_sum4, hquad_GT X]
      let A_t := (admLapse4 g4 p) ^ 2 * (X 0) ^ 2
      let B_t := dotProduct (fun i => w i) ((admSpatialBlock4 g4 p).mulVec (fun i => w i))
      change (X 0) ^ 2 + ∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2 ≤ 4 * Λ ^ 4 * (A_t + B_t)
      have hA : 0 ≤ A_t := by dsimp [A_t]; positivity
      have hB : 0 ≤ B_t := le_trans (by positivity) hsp_bds.1
      have hcoeff0 : (1 + 2 * Λ ^ 2) * Λ ^ 2 ≤ 4 * Λ ^ 4 := by
        have : 1 + 2 * Λ ^ 2 ≤ 4 * Λ ^ 2 := by linarith
        nlinarith
      have hcoeff1 : 2 * Λ ≤ 4 * Λ ^ 4 := by nlinarith
      calc (X 0) ^ 2 + ∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2
          ≤ (1 + 2 * Λ ^ 2) * (X 0) ^ 2 + 2 * ‖w‖ ^ 2 := by linarith
        _ ≤ (1 + 2 * Λ ^ 2) * (Λ ^ 2 * A_t) + 2 * (Λ * B_t) :=
            add_le_add (mul_le_mul_of_nonneg_left hn2_low (by positivity))
              (mul_le_mul_of_nonneg_left hw_low (by norm_num))
        _ = ((1 + 2 * Λ ^ 2) * Λ ^ 2) * A_t + (2 * Λ) * B_t := by ring
        _ ≤ (4 * Λ ^ 4) * A_t + (4 * Λ ^ 4) * B_t :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff0 hA)
              (mul_le_mul_of_nonneg_right hcoeff1 hB)
        _ = 4 * Λ ^ 4 * (A_t + B_t) := by ring
    · rw [hX_sum4, hquad_GT X]
      let S_x := ∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2
      have hX0_nn : 0 ≤ (X 0) ^ 2 := sq_nonneg _
      have hXs_nn : 0 ≤ S_x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : dotProduct (fun i => w i) ((admSpatialBlock4 g4 p).mulVec (fun i => w i)) ≤
          Λ * (2 * S_x + 2 * (X 0) ^ 2 * Λ ^ 2) :=
        le_trans hsp_bds.2 (mul_le_mul_of_nonneg_left hw_upper hΛ_pos.le)
      have hcoeff1 : Λ ^ 2 + 2 * Λ ^ 3 ≤ 3 * Λ ^ 3 := by
        have : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith
        linarith
      have hcoeff2 : 2 * Λ ≤ 3 * Λ ^ 3 := by nlinarith
      calc (admLapse4 g4 p) ^ 2 * (X 0) ^ 2 +
            dotProduct (fun i => w i) ((admSpatialBlock4 g4 p).mulVec (fun i => w i))
          ≤ Λ ^ 2 * (X 0) ^ 2 + Λ * (2 * S_x + 2 * (X 0) ^ 2 * Λ ^ 2) :=
            add_le_add hn2_high h1
        _ = (Λ ^ 2 + 2 * Λ ^ 3) * (X 0) ^ 2 + (2 * Λ) * S_x := by ring
        _ ≤ (3 * Λ ^ 3) * (X 0) ^ 2 + (3 * Λ ^ 3) * S_x :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hX0_nn)
              (mul_le_mul_of_nonneg_right hcoeff2 hXs_nn)
        _ = 3 * Λ ^ 3 * ((X 0) ^ 2 + S_x) := by ring
  obtain ⟨hb_ge1, _, hinv_cmp⟩ :=
    two_observer_causal_flux_and_metric_bounds4 hvac.lorentzian hp_adm hU_unit hT_unit hb_pos
  have hb_pos' : 0 < b_U := lt_of_lt_of_le zero_lt_one hb_ge1
  have hdual_le : ∀ {u v : Fin 4 → ℝ},
      dotProduct u ((g4 p).mulVec u) = -1 →
      dotProduct v ((g4 p).mulVec v) = -1 →
      (∀ w : Fin 4 → ℝ,
        (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v α β * w α * w β) ≤
          4 * b_U ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u α β * w α * w β)) →
      ∀ X : Fin 4 → ℝ,
        dotProduct X ((unitObserverMetric4 g4 p u).mulVec X) ≤
          4 * b_U ^ 2 * dotProduct X ((unitObserverMetric4 g4 p v).mulVec X) := by
    intro u v hu hv hcmp X
    obtain ⟨Ev, hEv_det, _, hEvEvt, hEvtGEv, _, _⟩ :=
      exists_adaptedLorentzianFrame4 hvac.lorentzian hp_adm hv
    have hEvEvinv : Ev * Ev⁻¹ = 1 := Matrix.mul_nonsing_inv Ev hEv_det
    let Gu := unitObserverMetric4 g4 p u
    let Gv := unitObserverMetric4 g4 p v
    let w : Fin 4 → ℝ := Gu.mulVec X
    have hXw : dotProduct X w = dotProduct (Ev⁻¹.mulVec X) (Evᵀ.mulVec w) := by
      have hX_eq : X = Ev.mulVec (Ev⁻¹.mulVec X) := by
        rw [Matrix.mulVec_mulVec, hEvEvinv, Matrix.one_mulVec]
      conv_lhs => rw [hX_eq]
      change ∑ α : Fin 4, (∑ a : Fin 4, Ev α a * (Ev⁻¹.mulVec X) a) * w α =
        ∑ a : Fin 4, (Ev⁻¹.mulVec X) a * (∑ α : Fin 4, Ev α a * w α)
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    have hcs : (dotProduct X w) ^ 2 ≤
        (∑ a : Fin 4, ((Ev⁻¹.mulVec X) a) ^ 2) * (∑ a : Fin 4, ((Evᵀ.mulVec w) a) ^ 2) := by
      rw [hXw]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Ev⁻¹.mulVec X) (Evᵀ.mulVec w)
    have hnorm_X : ∑ a : Fin 4, ((Ev⁻¹.mulVec X) a) ^ 2 = dotProduct X (Gv.mulVec X) := by
      have hX_eq : X = Ev.mulVec (Ev⁻¹.mulVec X) := by
        rw [Matrix.mulVec_mulVec, hEvEvinv, Matrix.one_mulVec]
      have h1 := matrix4_quad_mul_eq Ev Gv (Ev⁻¹.mulVec X) (Ev⁻¹.mulVec X)
      conv_rhs => rw [hX_eq, h1, hEvtGEv, Matrix.one_mulVec]
      simp [dotProduct, sq]
    have hnorm_w : ∑ a : Fin 4, ((Evᵀ.mulVec w) a) ^ 2 =
        ∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v α β * w α * w β := by
      have h1 : ∑ a : Fin 4, ((Evᵀ.mulVec w) a) ^ 2 = dotProduct w ((Ev * Evᵀ).mulVec w) := by
        have hq := matrix4_quad_mul_eq Evᵀ 1 w w
        rw [Matrix.mul_one, Matrix.transpose_transpose] at hq
        rw [← hq, Matrix.one_mulVec]
        simp [dotProduct, sq]
      rw [h1, hEvEvt]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hw_Gu : (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u α β * w α * w β) =
        dotProduct X w := by
      have hGu_inv : unitObserverInv4 g4 p u * Gu = 1 :=
        (unitObserverMetric4_mul_inv g4 p u hsym
          (isUnit_det_of_lorentzian hvac.lorentzian hp_adm) hu).2
      have hsum_dot : (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u α β * w α * w β) =
          dotProduct w ((unitObserverInv4 g4 p u).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [hsum_dot]
      dsimp [w]
      rw [Matrix.mulVec_mulVec, hGu_inv, Matrix.one_mulVec]
      have hGu_sym := unitObserverMetric4_isSymm hsym u
      have hGu_sym_entry : ∀ α β : Fin 4, Gu α β = Gu β α := fun α β =>
        congrFun (congrFun hGu_sym.eq β) α
      change ∑ β : Fin 4, (∑ α : Fin 4, Gu β α * X α) * X β =
        ∑ α : Fin 4, X α * ∑ β : Fin 4, Gu α β * X β
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hGu_sym_entry α β]; ring
    rw [hnorm_X, hnorm_w] at hcs
    have hsq_le : (dotProduct X w) ^ 2 ≤
        dotProduct X (Gv.mulVec X) * (4 * b_U ^ 2 * dotProduct X w) := by
      have hGv_nn : 0 ≤ dotProduct X (Gv.mulVec X) := by
        rw [← hnorm_X]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left (hcmp w) hGv_nn
      rw [hw_Gu] at hm
      exact le_trans hcs hm
    have hGu_nn : 0 ≤ dotProduct X w :=
      unitObserverMetric4_quad_nonneg hvac.lorentzian hp_adm hu X
    by_cases h0 : dotProduct X w = 0
    · dsimp [w] at h0; rw [h0]
      exact mul_nonneg (by positivity) (unitObserverMetric4_quad_nonneg hvac.lorentzian hp_adm hv X)
    · have hpos : 0 < dotProduct X w := lt_of_le_of_ne hGu_nn (Ne.symm h0)
      have hmul : dotProduct X w * dotProduct X w ≤
          (4 * b_U ^ 2 * dotProduct X (Gv.mulVec X)) * dotProduct X w := by
        linarith [sq (dotProduct X w)]
      exact le_of_mul_le_mul_right hmul hpos
  have hGU_GT : ∀ X : Fin 4 → ℝ,
      (4 * b_U ^ 2)⁻¹ * dotProduct X (G_T.mulVec X) ≤ dotProduct X (G_U.mulVec X) ∧
      dotProduct X (G_U.mulVec X) ≤ 4 * b_U ^ 2 * dotProduct X (G_T.mulVec X) := by
    intro X
    have hupper : dotProduct X (G_U.mulVec X) ≤ 4 * b_U ^ 2 * dotProduct X (G_T.mulVec X) :=
      hdual_le hU_unit hT_unit
        (fun w => by
          have h1 := (hinv_cmp w).1
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * b_U ^ 2)
          rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2) X
    have hlower_raw : dotProduct X (G_T.mulVec X) ≤ 4 * b_U ^ 2 * dotProduct X (G_U.mulVec X) :=
      hdual_le hT_unit hU_unit (fun w => (hinv_cmp w).2) X
    refine ⟨?_, hupper⟩
    have h1 := mul_le_mul_of_nonneg_left hlower_raw (by positivity : (0 : ℝ) ≤ (4 * b_U ^ 2)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h1
  have hGU_eucl : ∀ X : Fin 4 → ℝ,
      dotProduct X (G_U.mulVec X) ≤ 12 * Λ ^ 3 * b_U ^ 2 * (∑ μ : Fin 4, (X μ) ^ 2) ∧
      (∑ μ : Fin 4, (X μ) ^ 2) ≤ 16 * Λ ^ 4 * b_U ^ 2 * dotProduct X (G_U.mulVec X) := by
    intro X
    constructor
    · calc dotProduct X (G_U.mulVec X)
          ≤ 4 * b_U ^ 2 * dotProduct X (G_T.mulVec X) := (hGU_GT X).2
        _ ≤ 4 * b_U ^ 2 * (3 * Λ ^ 3 * (∑ μ : Fin 4, (X μ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hGT_eucl X).2 (by positivity)
        _ = 12 * Λ ^ 3 * b_U ^ 2 * (∑ μ : Fin 4, (X μ) ^ 2) := by ring
    · have hlow_GT : dotProduct X (G_T.mulVec X) ≤ 4 * b_U ^ 2 * dotProduct X (G_U.mulVec X) := by
        have h1 := mul_le_mul_of_nonneg_left (hGU_GT X).1 (by positivity : (0 : ℝ) ≤ 4 * b_U ^ 2)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
      calc ∑ μ : Fin 4, (X μ) ^ 2
          ≤ 4 * Λ ^ 4 * dotProduct X (G_T.mulVec X) := (hGT_eucl X).1
        _ ≤ 4 * Λ ^ 4 * (4 * b_U ^ 2 * dotProduct X (G_U.mulVec X)) :=
            mul_le_mul_of_nonneg_left hlow_GT (by positivity)
        _ = 16 * Λ ^ 4 * b_U ^ 2 * dotProduct X (G_U.mulVec X) := by ring
  obtain ⟨_, _, _, _, _, hGU_quad, _⟩ :=
    lorentzOrthonormalFrame_props hvac.lorentzian hp_adm horth
  have hframe_le : ∀ a μ : Fin 4, |frame a μ| ≤ 4 * Λ ^ 2 * b_U := by
    intro a μ
    have hGU_one : dotProduct (frame a) (G_U.mulVec (frame a)) = 1 := by
      have hq := hGU_quad (frame a)
      change dotProduct (frame a) (G_U.mulVec (frame a)) =
        (- dotProduct (frame a) ((g4 p).mulVec (frame 0))) ^ 2 +
          ∑ A : Fin 3, (dotProduct (frame a) ((g4 p).mulVec (frame (spatialIdx4 A)))) ^ 2 at hq
      rw [hq, horth a 0, Fin.sum_univ_three, horth a (spatialIdx4 0),
          horth a (spatialIdx4 1), horth a (spatialIdx4 2)]
      have hs1 : spatialIdx4 0 = (1 : Fin 4) := rfl
      have hs2 : spatialIdx4 1 = (2 : Fin 4) := rfl
      have hs3 : spatialIdx4 2 = (3 : Fin 4) := rfl
      rw [hs1, hs2, hs3]
      fin_cases a <;> simp [minkowskiMetric4]
    have hsq_le : (frame a μ) ^ 2 ≤ (4 * Λ ^ 2 * b_U) ^ 2 := by
      calc (frame a μ) ^ 2
          ≤ ∑ ν : Fin 4, (frame a ν) ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
        _ ≤ 16 * Λ ^ 4 * b_U ^ 2 * dotProduct (frame a) (G_U.mulVec (frame a)) :=
            (hGU_eucl (frame a)).2
        _ = (4 * Λ ^ 2 * b_U) ^ 2 := by rw [hGU_one]; ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  exact ⟨hGT_eucl, hGU_GT, hGU_eucl, hframe_le⟩

/-- **Canonical `C^∞` Normal Geodesic + Parallel-Frame Patch (`𝒟_open`, `Z`)**:
For any `ShrinkingVacuumEndWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`) and anchor slice `0 < a ≤ R`,
gluing local bump-cutoff global flows across a countable compact exhaustion of
`Ω_20 = state20Pos ⁻¹' windowAdmOpen4 W` yields an open domain `𝒟_open ⊆ ℝ × Vec3` and a jointly
`C^∞` map `Z : ℝ × Vec3 → State20` (`ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open`) that:
1. contains `{0} × {y | (-a, y) ∈ windowAdmOpen4 W}` (hence `{0} × closedBall 0 a`) with
   `Z (0, y) = initState20 g4 a y`;
2. is star-shaped in `s` (`θ ∈ [0, 1] → (θ * s, y) ∈ 𝒟_open`) and maps into `Ω_20`;
3. satisfies the autonomous ODE `∂_s Z(s, y) = geodesicFrameSpray20 g4 (Z(s, y))` and exact
   `g4`-Lorentzian orthonormality everywhere on `𝒟_open`;
4. uniquely captures every `Ω_20`-valued integral curve starting at `initState20 g4 a y`; and
5. continues past any `s₁ > 0` whenever `q([0, s₁), y)` stays inside a truncated cone
   `{q ∈ shrinkingCone4 R | q 0 ≤ -r}` (`0 < r ≤ a`). -/
theorem exists_canonical_geodesic_patch20 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ R) :
    let g4 := dev.pullbackMetric Φ
    let Y_adm : Set Vec3 := {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
    ∃ (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20),
      IsOpen 𝒟_open ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open ∧
      (∀ y ∈ Y_adm, ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 g4 a y) ∧
      (∀ y ∈ Metric.closedBall (0 : Vec3) a, y ∈ Y_adm) ∧
      (∀ p ∈ 𝒟_open,
        p.2 ∈ Y_adm ∧
        state20Pos (Z p) ∈ windowAdmOpen4 W ∧
        ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → (θ * p.1, p.2) ∈ 𝒟_open) ∧
      (∀ p ∈ 𝒟_open,
        HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 g4 (Z p)) p.1) ∧
      (∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
        dotProduct (state20Frame (Z p) b)
          ((g4 (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
          minkowskiMetric4 (state20Pos (Z p)) b c) ∧
      (∀ {y : Vec3} (_hy : y ∈ Y_adm) {s₁ : ℝ} (_hs₁ : 0 ≤ s₁) {z : ℝ → State20},
        z 0 = initState20 g4 a y →
        (∀ s ∈ Icc 0 s₁, state20Pos (z s) ∈ windowAdmOpen4 W) →
        (∀ s ∈ Icc 0 s₁, HasDerivWithinAt z (geodesicFrameSpray20 g4 (z s)) (Icc 0 s₁) s) →
        ∀ s ∈ Icc 0 s₁, (s, y) ∈ 𝒟_open ∧ Z (s, y) = z s) ∧
      (∀ {y : Vec3} (_hy : y ∈ Metric.closedBall (0 : Vec3) a)
         {r s₁ : ℝ} (_hr_pos : 0 < r) (_hr_le : r ≤ a) (_hs₁ : 0 < s₁),
        (∀ s ∈ Ico 0 s₁,
          (s, y) ∈ 𝒟_open ∧
          state20Pos (Z (s, y)) ∈ shrinkingCone4 R ∧
          (state20Pos (Z (s, y))) 0 ≤ -r) →
        (s₁, y) ∈ 𝒟_open ∧
        state20Pos (Z (s₁, y)) ∈ shrinkingCone4 R ∧
        (state20Pos (Z (s₁, y))) 0 ≤ -r) := by
  intro g4 Y_adm
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, _, _, _⟩ := windowAdmOpen4_props dev W
  let Ω_20 : Set State20 := state20Pos ⁻¹' windowAdmOpen4 W
  have hΩ20_open : IsOpen Ω_20 := hU_adm.preimage state20Pos.continuous
  have hY_open : IsOpen Y_adm :=
    hU_adm.preimage (contDiff_mkSpacetimePt4_slice (-a)).continuous
  have hball_Y : ∀ y ∈ Metric.closedBall (0 : Vec3) a, y ∈ Y_adm := by
    intro y hy
    apply hcone_sub
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy
  have hinit_cd : ContDiffOn ℝ (⊤ : ℕ∞) (initState20 g4 a) Y_adm :=
    contDiffOn_initState20 dev W a
  have hinit_in : ∀ y ∈ Y_adm, initState20 g4 a y ∈ Ω_20 := by
    intro y hy; change state20Pos (initState20 g4 a y) ∈ windowAdmOpen4 W
    dsimp [initState20]; rw [state20Pos_mkState20]; exact hy
  have hspray_cd : ContDiffOn ℝ (⊤ : ℕ∞) (geodesicFrameSpray20 g4) Ω_20 :=
    contDiffOn_geodesicFrameSpray20 hU_adm hg4_cd hvac.lorentzian
  classical
  let K_exh : ℕ → Set State20 := fun n =>
    if Ω_20 = univ then Metric.closedBall (0 : State20) ((n : ℝ) + 1)
    else Metric.closedBall (0 : State20) ((n : ℝ) + 1) ∩
      {z : State20 | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist z Ω_20ᶜ}
  have hK_cpt : ∀ n : ℕ, IsCompact (K_exh n) := by
    intro n; dsimp [K_exh]
    split_ifs
    · exact isCompact_closedBall _ _
    · exact (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Ω_20ᶜ))
  have hK_sub : ∀ n : ℕ, K_exh n ⊆ Ω_20 := by
    intro n z hz; dsimp [K_exh] at hz
    split_ifs at hz with huniv
    · rw [huniv]; trivial
    · by_contra hz_not
      have h0 : Metric.infDist z Ω_20ᶜ ≤ dist z z :=
        Metric.infDist_le_dist_of_mem (show z ∈ Ω_20ᶜ from hz_not)
      rw [dist_self] at h0
      have hlow : ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist z Ω_20ᶜ := hz.2
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hK_cover_compact : ∀ {C : Set State20}, IsCompact C → C ⊆ Ω_20 → ∃ n : ℕ, C ⊆ K_exh n := by
    intro C hC_cpt hC_sub
    obtain ⟨R_C, hR_C⟩ := hC_cpt.isBounded.subset_closedBall (0 : State20)
    by_cases huniv : Ω_20 = univ
    · refine ⟨Nat.ceil (max 0 R_C), fun z hz => ?_⟩
      dsimp [K_exh]
      rw [ite_eq_left_iff.mpr fun h => (h huniv).elim]
      exact Metric.closedBall_subset_closedBall
        (by linarith [Nat.le_ceil (max 0 R_C), le_max_right (0 : ℝ) R_C]) (hR_C hz)
    · have hcompl_ne : Ω_20ᶜ.Nonempty := nonempty_compl.mpr huniv
      have hrad : ∀ x ∈ C, ∃ r > (0 : ℝ), Metric.ball x r ⊆ Ω_20 :=
        fun x hx => Metric.isOpen_iff.mp hΩ20_open x (hC_sub hx)
      choose r_fn hr_pos hr_sub using fun (x : C) => hrad x.1 x.2
      have hcov : C ⊆ ⋃ x : C, Metric.ball x.1 (r_fn x / 2) := fun z hz =>
        mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by linarith [hr_pos ⟨z, hz⟩])⟩
      obtain ⟨S, hS_cov⟩ := hC_cpt.elim_finite_subcover (fun x : C => Metric.ball x.1 (r_fn x / 2))
        (fun _ => Metric.isOpen_ball) hcov
      by_cases hC_emp : C = ∅
      · refine ⟨0, ?_⟩; rw [hC_emp]; exact empty_subset _
      · obtain ⟨z₀, hz₀⟩ := nonempty_iff_ne_empty.mpr hC_emp
        rcases mem_iUnion₂.mp (hS_cov hz₀) with ⟨x₀, hx₀S, _⟩
        let δ : ℝ := S.inf' ⟨x₀, hx₀S⟩ (fun x => r_fn x / 2)
        have hδ_pos : 0 < δ :=
          (Finset.lt_inf'_iff ⟨x₀, hx₀S⟩).mpr fun x _ => by linarith [hr_pos x]
        let N_idx : ℕ := Nat.ceil (max (max 0 R_C) δ⁻¹)
        have hN_ge_R : R_C ≤ (N_idx : ℝ) + 1 := by
          linarith [Nat.le_ceil (max (max 0 R_C) δ⁻¹),
            le_trans (le_max_right 0 R_C) (le_max_left (max 0 R_C) δ⁻¹)]
        have hN_inv_le : ((N_idx : ℝ) + 1)⁻¹ ≤ δ := by
          have h1 : δ⁻¹ ≤ (N_idx : ℝ) + 1 := by
            linarith [Nat.le_ceil (max (max 0 R_C) δ⁻¹), le_max_right (max 0 R_C) δ⁻¹]
          exact (inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < (N_idx : ℝ) + 1)).mpr
            (by have hm := mul_le_mul_of_nonneg_right h1 hδ_pos.le
                rwa [inv_mul_cancel₀ hδ_pos.ne'] at hm)
        refine ⟨N_idx, fun z hz => ?_⟩
        dsimp [K_exh]
        rw [ite_eq_right_iff.mpr fun h => (huniv h).elim]
        refine ⟨Metric.closedBall_subset_closedBall hN_ge_R (hR_C hz), ?_⟩
        rcases mem_iUnion₂.mp (hS_cov hz) with ⟨x, hxS, hzx⟩
        have hδ_le_rx : δ ≤ r_fn x / 2 := Finset.inf'_le _ hxS
        have hinf_ge : r_fn x / 2 ≤ Metric.infDist z Ω_20ᶜ := by
          refine (Metric.le_infDist hcompl_ne).mpr fun w hw => ?_
          have hx_le_w : r_fn x ≤ dist x.1 w :=
            not_lt.mp fun hlt => hw (hr_sub x (by simpa [dist_comm] using hlt))
          have htri : dist x.1 w ≤ dist x.1 z + dist z w := dist_triangle x.1 z w
          have hxz : dist x.1 z < r_fn x / 2 := by simpa [Metric.mem_ball, dist_comm] using hzx
          linarith
        exact le_trans hN_inv_le (le_trans hδ_le_rx hinf_ge)
  have hex_ext : ∀ n : ℕ, ∃ (U_eq : Set State20) (V_ext : State20 → State20) (K_lip : ℝ),
      IsOpen U_eq ∧ K_exh n ⊆ U_eq ∧ U_eq ⊆ Ω_20 ∧
      ContDiff ℝ (⊤ : ℕ∞) V_ext ∧
      (∀ z ∈ U_eq, V_ext z = geodesicFrameSpray20 g4 z) ∧
      0 ≤ K_lip ∧ (∀ z, ‖fderiv ℝ V_ext z‖ ≤ K_lip) :=
    fun n => exists_global_smooth_extension_on_compact (hK_cpt n) hΩ20_open (hK_sub n) hspray_cd
  choose U_eq V_ext K_lip hUeq_open hK_Ueq hUeq_Ω hV_cd hV_eq hKlip_nn hV_fderiv using hex_ext
  have hex_flow : ∀ n : ℕ, ∃ flow : ℝ → State20 → State20,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × State20 => flow p.1 p.2) ∧
      (∀ z, flow 0 z = z) ∧
      (∀ s z, HasDerivAt (fun t => flow t z) (V_ext n (flow s z)) s) ∧
      (∀ s₁ s₂ z, flow (s₁ + s₂) z = flow s₁ (flow s₂ z)) :=
    fun n => exists_global_smooth_ode_flow (hV_cd n) (hKlip_nn n) (hV_fderiv n)
  choose flow hflow_cd hflow_zero hflow_deriv _ using hex_flow
  have hv_lip_n : ∀ n : ℕ, LipschitzWith (⟨K_lip n, hKlip_nn n⟩ : ℝ≥0) (V_ext n) := fun n => by
    have hdiff_n : Differentiable ℝ (V_ext n) := (hV_cd n).differentiable (by simp)
    exact lipschitzWith_iff_norm_sub_le.mpr fun x y =>
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff_n.differentiableAt)
        (fun z _ => hV_fderiv n z) convex_univ (mem_univ y) (mem_univ x)
  let Z_n : ℕ → ℝ × Vec3 → State20 := fun n p => flow n p.1 (initState20 g4 a p.2)
  have hZn_cd : ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (Z_n n) ((univ : Set ℝ) ×ˢ Y_adm) := by
    intro n
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (p.1, initState20 g4 a p.2)) ((univ : Set ℝ) ×ˢ Y_adm) :=
      contDiff_fst.contDiffOn.prodMk (hinit_cd.comp contDiff_snd.contDiffOn (fun _ hp => hp.2))
    exact (hflow_cd n).comp_contDiffOn harg
  let 𝒟_n : ℕ → Set (ℝ × Vec3) := fun n =>
    {p : ℝ × Vec3 | p.2 ∈ Y_adm ∧ ∀ θ : UnitInterval01, Z_n n (θ.1 * p.1, p.2) ∈ U_eq n}
  have h𝒟n_open : ∀ n : ℕ, IsOpen (𝒟_n n) := by
    intro n
    rw [Metric.isOpen_iff]
    rintro p₀ ⟨hy₀, hseg₀⟩
    let Dom_prod : Set ((ℝ × Vec3) × UnitInterval01) :=
      ((univ : Set ℝ) ×ˢ Y_adm) ×ˢ (univ : Set UnitInterval01)
    let Φ_seg : (ℝ × Vec3) × UnitInterval01 → State20 :=
      fun q => flow n (q.2.1 * q.1.1) (initState20 g4 a q.1.2)
    have hW_open : IsOpen {q : (ℝ × Vec3) × UnitInterval01 |
        q.1.2 ∈ Y_adm ∧ Φ_seg q ∈ U_eq n} := by
      have hcont_on : ContinuousOn Φ_seg Dom_prod := by
        have h1 : ContinuousOn (fun q : (ℝ × Vec3) × UnitInterval01 =>
            (q.2.1 * q.1.1, initState20 g4 a q.1.2)) Dom_prod :=
          ((continuous_subtype_val.comp continuous_snd).mul
            (continuous_fst.comp continuous_fst)).continuousOn.prodMk
            (hinit_cd.continuousOn.comp (continuous_snd.comp continuous_fst).continuousOn
              (fun _ hq => hq.1.2))
        exact (hflow_cd n).continuous.comp_continuousOn h1
      have hdom_open : IsOpen Dom_prod := (isOpen_univ.prod hY_open).prod isOpen_univ
      have heq_set : {q : (ℝ × Vec3) × UnitInterval01 | q.1.2 ∈ Y_adm ∧ Φ_seg q ∈ U_eq n} =
          Dom_prod ∩ Φ_seg ⁻¹' (U_eq n) := by
        ext q; simp [Dom_prod]
      rw [heq_set]
      exact hcont_on.isOpen_inter_preimage hdom_open (hUeq_open n)
    have hrad_θ : ∀ θ : UnitInterval01, ∃ r > (0 : ℝ),
        Metric.ball p₀ r ×ˢ Metric.ball θ r ⊆
          {q : (ℝ × Vec3) × UnitInterval01 | q.1.2 ∈ Y_adm ∧ Φ_seg q ∈ U_eq n} := by
      intro θ
      have hmem : (p₀, θ) ∈ {q : (ℝ × Vec3) × UnitInterval01 | q.1.2 ∈ Y_adm ∧ Φ_seg q ∈ U_eq n} :=
        ⟨hy₀, hseg₀ θ⟩
      rcases Metric.isOpen_iff.mp hW_open (p₀, θ) hmem with ⟨r, hr, hsub⟩
      refine ⟨r, hr, fun q hq => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hq.1 hq.2
    choose r_θ hr_θ hsub_θ using hrad_θ
    obtain ⟨T_fin, hT_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : UnitInterval01 => Metric.ball θ (r_θ θ))
      (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (hr_θ θ)⟩)
    have h01 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : UnitInterval01) ∈ (univ : Set UnitInterval01) := trivial
    rcases mem_iUnion₂.mp (hT_cov h01) with ⟨θ₀, hθ₀T, _⟩
    let r_min : ℝ := T_fin.inf' ⟨θ₀, hθ₀T⟩ r_θ
    have hr_min_pos : 0 < r_min :=
      (Finset.lt_inf'_iff ⟨θ₀, hθ₀T⟩).mpr fun θ _ => hr_θ θ
    refine ⟨r_min, hr_min_pos, fun p hp => ?_⟩
    have hp_θ₀ : (p, θ₀) ∈ Metric.ball p₀ (r_θ θ₀) ×ˢ Metric.ball θ₀ (r_θ θ₀) :=
      ⟨Metric.ball_subset_ball (Finset.inf'_le _ hθ₀T) hp, Metric.mem_ball_self (hr_θ θ₀)⟩
    refine ⟨(hsub_θ θ₀ hp_θ₀).1, fun θ => ?_⟩
    rcases mem_iUnion₂.mp (hT_cov (mem_univ θ)) with ⟨θ₁, hθ₁T, hθ_in⟩
    have hp_θ₁ : (p, θ) ∈ Metric.ball p₀ (r_θ θ₁) ×ˢ Metric.ball θ₁ (r_θ θ₁) :=
      ⟨Metric.ball_subset_ball (Finset.inf'_le _ hθ₁T) hp, hθ_in⟩
    exact (hsub_θ θ₁ hp_θ₁).2
  have hZn_agree : ∀ n m : ℕ, ∀ p ∈ 𝒟_n n ∩ 𝒟_n m, Z_n n p = Z_n m p := by
    rintro n m ⟨s, y⟩ ⟨⟨_, hseg_n⟩, ⟨_, hseg_m⟩⟩
    let γ₁ : ℝ → State20 := fun τ => flow n (τ * s) (initState20 g4 a y)
    let γ₂ : ℝ → State20 := fun τ => flow m (τ * s) (initState20 g4 a y)
    have hγ₁_cont : Continuous γ₁ :=
      (hflow_cd n).continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have hγ₂_cont : Continuous γ₂ :=
      (hflow_cd m).continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    let C_seg : Set State20 := γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1
    have hC_cpt : IsCompact C_seg :=
      (isCompact_Icc.image hγ₁_cont).union (isCompact_Icc.image hγ₂_cont)
    have hC_sub : C_seg ⊆ Ω_20 := by
      rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
      · exact hUeq_Ω n (hseg_n ⟨τ, hτ⟩)
      · exact hUeq_Ω m (hseg_m ⟨τ, hτ⟩)
    obtain ⟨k, hk_sub⟩ := hK_cover_compact hC_cpt hC_sub
    let K_nn : ℝ≥0 := ⟨|s| * K_lip k, mul_nonneg (abs_nonneg s) (hKlip_nn k)⟩
    have hv_lip : LipschitzWith K_nn (fun z : State20 => s • V_ext k z) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have h2 := (hv_lip_n k).norm_sub_le z₁ z₂
      dsimp [K_nn]
      calc |s| * ‖V_ext k z₁ - V_ext k z₂‖
          ≤ |s| * (K_lip k * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
        _ = (|s| * K_lip k) * ‖z₁ - z₂‖ := by ring
    have hγ₁_ode : ∀ τ ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt γ₁ (s • V_ext k (γ₁ τ)) (Ici τ) τ := by
      intro τ hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
      have hd_raw :=
        (hflow_deriv n (τ * s) (initState20 g4 a y)).scomp τ ((hasDerivAt_id τ).mul_const s)
      have hd : HasDerivAt γ₁ (s • V_ext n (γ₁ τ)) τ := by
        simpa only [γ₁, Function.comp_def, id_eq, one_mul] using hd_raw
      have heq_n : V_ext n (γ₁ τ) = geodesicFrameSpray20 g4 (γ₁ τ) :=
        hV_eq n (γ₁ τ) (hseg_n ⟨τ, hτ_icc⟩)
      have heq_k : V_ext k (γ₁ τ) = geodesicFrameSpray20 g4 (γ₁ τ) :=
        hV_eq k (γ₁ τ) (hK_Ueq k (hk_sub (Or.inl ⟨τ, hτ_icc, rfl⟩)))
      rw [heq_n, ← heq_k] at hd
      exact hd.hasDerivWithinAt
    have hγ₂_ode : ∀ τ ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt γ₂ (s • V_ext k (γ₂ τ)) (Ici τ) τ := by
      intro τ hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
      have hd_raw :=
        (hflow_deriv m (τ * s) (initState20 g4 a y)).scomp τ ((hasDerivAt_id τ).mul_const s)
      have hd : HasDerivAt γ₂ (s • V_ext m (γ₂ τ)) τ := by
        simpa only [γ₂, Function.comp_def, id_eq, one_mul] using hd_raw
      have heq_m : V_ext m (γ₂ τ) = geodesicFrameSpray20 g4 (γ₂ τ) :=
        hV_eq m (γ₂ τ) (hseg_m ⟨τ, hτ_icc⟩)
      have heq_k : V_ext k (γ₂ τ) = geodesicFrameSpray20 g4 (γ₂ τ) :=
        hV_eq k (γ₂ τ) (hK_Ueq k (hk_sub (Or.inr ⟨τ, hτ_icc, rfl⟩)))
      rw [heq_m, ← heq_k] at hd
      exact hd.hasDerivWithinAt
    have heq01 := ODE_solution_unique (v := fun _ z => s • V_ext k z)
      (fun _ => hv_lip) hγ₁_cont.continuousOn hγ₁_ode hγ₂_cont.continuousOn hγ₂_ode
      (by simp [γ₁, γ₂, hflow_zero])
    have h1 := heq01 ⟨zero_le_one, le_rfl⟩
    simpa [γ₁, γ₂, Z_n] using h1
  let 𝒟_open : Set (ℝ × Vec3) := ⋃ n : ℕ, 𝒟_n n
  have h𝒟_open : IsOpen 𝒟_open := isOpen_iUnion h𝒟n_open
  let Z : ℝ × Vec3 → State20 := fun p =>
    if h : ∃ n : ℕ, p ∈ 𝒟_n n then Z_n (Nat.find h) p else 0
  have hZ_eq_on : ∀ n : ℕ, ∀ p ∈ 𝒟_n n, Z p = Z_n n p := by
    intro n p hp
    have hex : ∃ m : ℕ, p ∈ 𝒟_n m := ⟨n, hp⟩
    dsimp [Z]
    split_ifs
    exact hZn_agree (Nat.find hex) n p ⟨Nat.find_spec hex, hp⟩
  have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    rcases mem_iUnion.mp hp with ⟨n, hpn⟩
    have hev : Z =ᶠ[nhds p] Z_n n := by
      filter_upwards [(h𝒟n_open n).mem_nhds hpn] with q hq
      exact hZ_eq_on n q hq
    have hp_dom : p ∈ (univ : Set ℝ) ×ˢ Y_adm := ⟨trivial, hpn.1⟩
    exact ((hZn_cd n).contDiffAt ((isOpen_univ.prod hY_open).mem_nhds hp_dom)).congr_of_eventuallyEq hev
  have hZ_zero : ∀ y ∈ Y_adm, ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 g4 a y := by
    intro y hy
    obtain ⟨n, hn⟩ := hK_cover_compact (isCompact_singleton (x := initState20 g4 a y))
      (singleton_subset_iff.mpr (hinit_in y hy))
    have h0n : ((0 : ℝ), y) ∈ 𝒟_n n := by
      refine ⟨hy, fun θ => ?_⟩
      dsimp [Z_n]; rw [mul_zero, hflow_zero]
      exact hK_Ueq n (hn rfl)
    refine ⟨mem_iUnion.mpr ⟨n, h0n⟩, ?_⟩
    rw [hZ_eq_on n (0, y) h0n]
    dsimp [Z_n]; rw [hflow_zero]
  have hZ_star : ∀ p ∈ 𝒟_open,
      p.2 ∈ Y_adm ∧ state20Pos (Z p) ∈ windowAdmOpen4 W ∧
      ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → (θ * p.1, p.2) ∈ 𝒟_open := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨n, hpn⟩
    refine ⟨hpn.1, ?_, fun θ hθ => mem_iUnion.mpr ⟨n, hpn.1, fun η => ?_⟩⟩
    · rw [hZ_eq_on n p hpn]
      have h1 := hpn.2 ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      rw [one_mul] at h1
      exact hUeq_Ω n h1
    · have hprod : η.1 * (θ * p.1) = (η.1 * θ) * p.1 := by ring
      have hηθ : η.1 * θ ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg η.2.1 hθ.1, by nlinarith [η.2.1, η.2.2, hθ.1, hθ.2]⟩
      dsimp [Z_n]
      rw [hprod]
      exact hpn.2 ⟨η.1 * θ, hηθ⟩
  have hZ_ode : ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 g4 (Z p)) p.1 := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨n, hpn⟩
    have hev : (fun τ => Z (τ, p.2)) =ᶠ[nhds p.1] (fun τ => Z_n n (τ, p.2)) := by
      have hpre : (fun τ : ℝ => (τ, p.2)) ⁻¹' (𝒟_n n) ∈ nhds p.1 :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          ((h𝒟n_open n).mem_nhds hpn)
      filter_upwards [hpre] with τ hτ
      exact hZ_eq_on n (τ, p.2) hτ
    have hd : HasDerivAt (fun τ => Z_n n (τ, p.2)) (V_ext n (Z_n n p)) p.1 :=
      hflow_deriv n p.1 (initState20 g4 a p.2)
    have hin : Z_n n p ∈ U_eq n := by
      have h1 := hpn.2 ⟨1, ⟨zero_le_one, le_rfl⟩⟩; rwa [one_mul] at h1
    rw [hV_eq n (Z_n n p) hin, ← hZ_eq_on n p hpn] at hd
    exact hd.congr_of_eventuallyEq hev
  have hZ_orth : ∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
      dotProduct (state20Frame (Z p) b)
        ((g4 (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
        minkowskiMetric4 (state20Pos (Z p)) b c := by
    rintro ⟨s, y⟩ hp b c
    have hy : y ∈ Y_adm := (hZ_star (s, y) hp).1
    have h0_eq := (hZ_zero y hy).2
    have h0_orth : dotProduct (state20Frame (Z (0, y)) b)
        ((g4 (state20Pos (Z (0, y)))).mulVec (state20Frame (Z (0, y)) c)) =
        minkowskiMetric4 (mkSpacetimePt4 (-a) y) b c := by
      rw [h0_eq]; dsimp [initState20]
      rw [state20Pos_mkState20]
      have hfr_b : state20Frame (mkState20 (mkSpacetimePt4 (-a) y)
          (initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y))) b =
          initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y) b := by
        ext μ; exact state20Frame_mkState20 _ _ b μ
      have hfr_c : state20Frame (mkState20 (mkSpacetimePt4 (-a) y)
          (initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y))) c =
          initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y) c := by
        ext μ; exact state20Frame_mkState20 _ _ c μ
      rw [hfr_b, hfr_c]
      exact initLorentzFrame4_orthonormal dev W hy b c
    rcases le_total 0 s with hs_nn | hs_np
    · have hseg_in : ∀ τ ∈ Icc 0 s, (τ, y) ∈ 𝒟_open := by
        intro τ hτ
        by_cases hs0 : s = 0
        · subst hs0; have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1; subst hτ0; exact hp
        · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
          have hθ : τ / s ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hτ.1 hs_pos.le, (div_le_one hs_pos).mpr hτ.2⟩
          have hm := (hZ_star (s, y) hp).2.2 (τ / s) hθ
          rwa [div_mul_cancel₀ _ hs_pos.ne'] at hm
      have hconst := geodesicFrameSpray20_inner_const hU_adm
        (fun α β => (hg4_cd α β).of_le (by simp)) hvac.lorentzian hs_nn
        (fun τ hτ => (hZ_star (τ, y) (hseg_in τ hτ)).2.1)
        (fun τ hτ => (hZ_ode (τ, y) (hseg_in τ hτ)).hasDerivWithinAt)
        b c ⟨hs_nn, le_rfl⟩
      rw [hconst, h0_orth]; rfl
    · have hseg_in : ∀ τ ∈ Icc s 0, (τ, y) ∈ 𝒟_open := by
        intro τ hτ
        by_cases hs0 : s = 0
        · subst hs0; have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1; subst hτ0; exact hp
        · have hs_neg : s < 0 := lt_of_le_of_ne hs_np hs0
          have hθ : τ / s ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg_of_nonpos hτ.2 hs_neg.le,
             by rw [div_le_iff_of_neg hs_neg, one_mul]; exact hτ.1⟩
          have hm := (hZ_star (s, y) hp).2.2 (τ / s) hθ
          rwa [div_mul_cancel₀ _ hs_neg.ne] at hm
      have hconst := geodesicFrameSpray20_inner_const hU_adm
        (fun α β => (hg4_cd α β).of_le (by simp)) hvac.lorentzian hs_np
        (fun τ hτ => (hZ_star (τ, y) (hseg_in τ hτ)).2.1)
        (fun τ hτ => (hZ_ode (τ, y) (hseg_in τ hτ)).hasDerivWithinAt)
        b c ⟨hs_np, le_rfl⟩
      rw [← hconst, h0_orth]; rfl
  have hZ_capture : ∀ {y : Vec3} (_hy : y ∈ Y_adm) {s₁ : ℝ} (_hs₁ : 0 ≤ s₁) {z : ℝ → State20},
      z 0 = initState20 g4 a y →
      (∀ s ∈ Icc 0 s₁, state20Pos (z s) ∈ windowAdmOpen4 W) →
      (∀ s ∈ Icc 0 s₁, HasDerivWithinAt z (geodesicFrameSpray20 g4 (z s)) (Icc 0 s₁) s) →
      ∀ s ∈ Icc 0 s₁, (s, y) ∈ 𝒟_open ∧ Z (s, y) = z s := by
    intro y hy s₁ hs₁ z hz0 hz_in hz_ode
    have hz_cont : ContinuousOn z (Icc 0 s₁) := fun s hs => (hz_ode s hs).continuousWithinAt
    obtain ⟨n, hn⟩ := hK_cover_compact (isCompact_Icc.image_of_continuousOn hz_cont)
      (by rintro _ ⟨s, hs, rfl⟩; exact hz_in s hs)
    have hz_ici : ∀ t ∈ Ico 0 s₁, HasDerivWithinAt z (V_ext n (z t)) (Ici t) t := by
      intro t ht
      have ht_icc : t ∈ Icc 0 s₁ := ⟨ht.1, ht.2.le⟩
      have hd := hz_ode t ht_icc
      rw [← hV_eq n (z t) (hK_Ueq n (hn ⟨t, ht_icc, rfl⟩))] at hd
      exact (hd.mono (fun u (hu : u ∈ Ico t s₁) => ⟨le_trans ht.1 hu.1, hu.2.le⟩)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
    have hfl_cont : Continuous (fun t => flow n t (initState20 g4 a y)) :=
      (hflow_cd n).continuous.comp (continuous_id.prodMk continuous_const)
    have heq := ODE_solution_unique (v := fun _ => V_ext n) (fun _ => hv_lip_n n)
      hz_cont hz_ici hfl_cont.continuousOn
      (fun t _ => (hflow_deriv n t (initState20 g4 a y)).hasDerivWithinAt)
      (by rw [hz0, hflow_zero])
    intro s hs
    have hs_in_n : (s, y) ∈ 𝒟_n n := by
      refine ⟨hy, fun θ => ?_⟩
      have hθs : θ.1 * s ∈ Icc 0 s₁ :=
        ⟨mul_nonneg θ.2.1 hs.1, le_trans (mul_le_of_le_one_left hs.1 θ.2.2) hs.2⟩
      have hfl_eq : flow n (θ.1 * s) (initState20 g4 a y) = z (θ.1 * s) := (heq hθs).symm
      dsimp [Z_n]
      rw [hfl_eq]
      exact hK_Ueq n (hn ⟨θ.1 * s, hθs, rfl⟩)
    exact ⟨mem_iUnion.mpr ⟨n, hs_in_n⟩, (hZ_eq_on n (s, y) hs_in_n).trans (heq hs).symm⟩
  have hZ_cont_strip : ∀ {y : Vec3} (_hy : y ∈ Metric.closedBall (0 : Vec3) a)
      {r s₁ : ℝ} (_hr_pos : 0 < r) (_hr_le : r ≤ a) (_hs₁ : 0 < s₁),
      (∀ s ∈ Ico 0 s₁,
        (s, y) ∈ 𝒟_open ∧
        state20Pos (Z (s, y)) ∈ shrinkingCone4 R ∧
        (state20Pos (Z (s, y))) 0 ≤ -r) →
      (s₁, y) ∈ 𝒟_open ∧
      state20Pos (Z (s₁, y)) ∈ shrinkingCone4 R ∧
      (state20Pos (Z (s₁, y))) 0 ≤ -r := by
    intro y hy r s₁ hr_pos hr_le hs₁ hico
    have hy_adm : y ∈ Y_adm := hball_Y y hy
    let K_pos : Set SpacetimePt4 :=
      {q : SpacetimePt4 | -R ≤ q 0 ∧ q 0 ≤ -r ∧ ‖spatialPart4 q‖ ≤ -q 0}
    have hKpos_sub : K_pos ⊆ shrinkingCone4 R := fun q hq =>
      ⟨hq.1, lt_of_le_of_lt hq.2.1 (neg_lt_zero.mpr hr_pos), hq.2.2⟩
    have hsp_cont : Continuous spatialPart4 := by
      have hrw : spatialPart4 = fun q : SpacetimePt4 =>
          ∑ i : Fin 3, (coordCLM4 (spatialIdx4 i) q) • basisVec3 i := by
        ext q j
        rw [piLp_sum_apply, Finset.sum_eq_single j]
        · simp [spatialPart4, basisVec3, coordCLM4, spatialIdx4]
        · intro i _ hne
          simp [basisVec3, PiLp.smul_apply, hne]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hrw]
      exact continuous_finsetSum _ fun i _ => (coordCLM4 (spatialIdx4 i)).continuous.smul continuous_const
    have hKpos_closed : IsClosed K_pos :=
      (isClosed_le continuous_const (coordCLM4 0).continuous).inter
        ((isClosed_le (coordCLM4 0).continuous continuous_const).inter
          (isClosed_le hsp_cont.norm (coordCLM4 0).continuous.neg))
    have hKpos_bdd : K_pos ⊆ Metric.closedBall (0 : SpacetimePt4) (2 * R) := by
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖q‖ ^ 2 ≤ (2 * R) ^ 2 := by
        have hq0_sq : (q 0) ^ 2 ≤ R ^ 2 := by
          have habs : |q 0| ≤ R := abs_le.mpr ⟨hq.1, by linarith [hq.2.1]⟩
          have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at h1
        have hsp_sq : ‖spatialPart4 q‖ ^ 2 ≤ R ^ 2 := by
          have h1 : ‖spatialPart4 q‖ ≤ R := le_trans hq.2.2 (by linarith [hq.1])
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hsum_q : ‖q‖ ^ 2 = (q 0) ^ 2 + ‖spatialPart4 q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
            Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs, spatialPart4_apply]
          have h1 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 4) = 1 := rfl
          have h2 : (⟨(1 : Fin 3).val + 1, by omega⟩ : Fin 4) = 2 := rfl
          have h3 : (⟨(2 : Fin 3).val + 1, by omega⟩ : Fin 4) = 3 := rfl
          rw [h1, h2, h3]; ring
        rw [hsum_q]; nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    obtain ⟨hH_cont, hH_nn, _⟩ :=
      continuousOn_windowDeformationMax4 dev W hr_pos (le_trans hr_le ha_le)
    let B_max : ℝ := Real.exp (2 * Λ * ∫ t in (-a)..(-r), windowDeformationMax4 dev Φ t)
    let C_20 : Set State20 :=
      {z : State20 | state20Pos z ∈ K_pos ∧
        ∀ b μ : Fin 4, |state20Frame z b μ| ≤ 4 * Λ ^ 2 * B_max}
    have hC20_closed : IsClosed C_20 := by
      have heq_set : C_20 = (state20Pos ⁻¹' K_pos) ∩
          ⋂ b : Fin 4, ⋂ μ : Fin 4, {z : State20 | |state20FrameComp b μ z| ≤ 4 * Λ ^ 2 * B_max} := by
        ext z; simp [C_20, state20FrameComp, state20Frame]
      rw [heq_set]
      exact (hKpos_closed.preimage state20Pos.continuous).inter
        (isClosed_iInter fun b => isClosed_iInter fun μ =>
          isClosed_le (state20FrameComp b μ).continuous.abs continuous_const)
    have hC20_cpt : IsCompact C_20 := by
      let R_20 : ℝ := 2 * R + 16 * (4 * Λ ^ 2 * B_max)
      refine (isCompact_closedBall (0 : State20) R_20).of_isClosed_subset hC20_closed fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hq_le : ‖state20Pos z‖ ≤ 2 * R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hKpos_bdd hz.1
      have hz_decomp : z = mkState20 (state20Pos z) (state20Frame z) := by
        ext k
        by_cases hk4 : k.val < 4
        · have h1 := state20Pos_mkState20 (state20Pos z) (state20Frame z)
          have h2 := congrArg (fun p : SpacetimePt4 => p ⟨k.val, hk4⟩) h1
          rw [state20Pos_apply, state20Pos_apply] at h2
          exact h2.symm
        · let b : Fin 4 := ⟨(k.val - 4) / 4, by omega⟩
          let μ : Fin 4 := ⟨(k.val - 4) % 4, by omega⟩
          have hk_eq : k = frameIdx20 b μ := by ext; dsimp [frameIdx20, b, μ]; omega
          rw [hk_eq]
          exact (state20Frame_mkState20 (state20Pos z) (state20Frame z) b μ).symm
      rw [hz_decomp]
      dsimp [mkState20]
      have hpos_norm : ‖∑ μ : Fin 4, state20Pos z μ • basisState20 ⟨μ.val, by omega⟩‖ ≤ 2 * R := by
        have hsq_eq : ‖∑ μ : Fin 4, state20Pos z μ • basisState20 ⟨μ.val, by omega⟩‖ ^ 2 =
            ‖state20Pos z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          have hterm : ∀ k : Fin 20,
              ((∑ μ : Fin 4, state20Pos z μ • basisState20 ⟨μ.val, by omega⟩) k) ^ 2 =
              if hk : k.val < 4 then (state20Pos z ⟨k.val, hk⟩) ^ 2 else 0 := by
            intro k
            rw [piLp_sum_apply]
            split_ifs with hk
            · rw [Finset.sum_eq_single (⟨k.val, hk⟩ : Fin 4)]
              · simp [PiLp.smul_apply, basisState20]
              · intro ν _ hne
                simp [PiLp.smul_apply, basisState20]
                intro h; exact (hne (Fin.ext (congrArg Fin.val h).symm)).elim
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have h0 : (∑ μ : Fin 4, (state20Pos z μ • basisState20 ⟨μ.val, by omega⟩) k) = 0 := by
                refine Finset.sum_eq_zero fun μ _ => ?_
                have hne : k ≠ ⟨μ.val, by omega⟩ := fun h => hk (by rw [h]; exact μ.isLt)
                simp [PiLp.smul_apply, basisState20, hne]
              rw [h0]; norm_num
          simp_rw [hterm]
          rw [Fin.sum_univ_four]
          have h20 : (Finset.univ : Finset (Fin 20)) =
              {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} := by
            decide
          rw [h20]
          simp
          ring
        exact (abs_le_of_sq_le_sq' (le_of_eq hsq_eq) (norm_nonneg _)).2.trans hq_le
      have hfr_norm : ‖∑ b : Fin 4, ∑ μ : Fin 4,
          state20Frame z b μ • basisState20 (frameIdx20 b μ)‖ ≤ 16 * (4 * Λ ^ 2 * B_max) := by
        calc ‖∑ b : Fin 4, ∑ μ : Fin 4, state20Frame z b μ • basisState20 (frameIdx20 b μ)‖
            ≤ ∑ b : Fin 4, ‖∑ μ : Fin 4, state20Frame z b μ • basisState20 (frameIdx20 b μ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ b : Fin 4, ∑ μ : Fin 4, ‖state20Frame z b μ • basisState20 (frameIdx20 b μ)‖ :=
              Finset.sum_le_sum fun b _ => norm_sum_le _ _
          _ ≤ ∑ _b : Fin 4, ∑ _μ : Fin 4, (4 * Λ ^ 2 * B_max) := by
              refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun μ _ => ?_
              have hb1 : ‖basisState20 (frameIdx20 b μ)‖ = 1 := by
                have hsq : ‖basisState20 (frameIdx20 b μ)‖ ^ 2 = 1 := by
                  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (frameIdx20 b μ)]
                  · simp [basisState20]
                  · intro k _ hne; simp [basisState20, hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                exact (sq_eq_one_iff.mp hsq).resolve_right
                  (by linarith [norm_nonneg (basisState20 (frameIdx20 b μ))])
              rw [norm_smul, Real.norm_eq_abs, hb1, mul_one]
              exact hz.2 b μ
          _ = 16 * (4 * Λ ^ 2 * B_max) := by simp; ring
      exact le_trans (norm_add_le _ _) (by dsimp [R_20]; linarith)
    have hC20_sub : C_20 ⊆ Ω_20 := fun z hz => hcone_sub (hKpos_sub hz.1)
    have hZ_in_C20 : ∀ s ∈ Ico 0 s₁, Z (s, y) ∈ C_20 := by
      intro s hs
      have hseg_ico : ∀ τ ∈ Icc 0 s, τ ∈ Ico 0 s₁ := fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
      have h0_eq := (hZ_zero y hy_adm).2
      have hz0_pos : (state20Pos (Z (0, y))) 0 = -a := by
        rw [h0_eq]; dsimp [initState20]; rw [state20Pos_mkState20, mkSpacetimePt4_zero]
      have hz0_vel : state20Frame (Z (0, y)) 0 = admObserverVec4 g4 (state20Pos (Z (0, y))) := by
        rw [h0_eq]; dsimp [initState20]; rw [state20Pos_mkState20]
        ext μ; exact state20Frame_mkState20 _ _ 0 μ
      have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W ha_pos ha_le hs.1
        hz0_pos hz0_vel
        (fun τ hτ => (hico τ (hseg_ico τ hτ)).2.1)
        (fun τ hτ => (hZ_ode (τ, y) (hico τ (hseg_ico τ hτ)).1).hasDerivWithinAt)
      obtain ⟨_, _, hb_ge1, _, _, hb_exp⟩ := hb_all s ⟨hs.1, le_rfl⟩
      have hqs_ge_a : -a ≤ (state20Pos (Z (s, y))) 0 := by
        rw [← hz0_pos]
        have hq_cont : ContinuousOn (fun τ => (state20Pos (Z (τ, y))) 0) (Icc 0 s) :=
          fun τ hτ => ((hb_all τ hτ).2.2.2.2.1).continuousWithinAt
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hq_cont
          (fun τ hτ => ((hb_all τ (interior_subset hτ)).2.2.2.2.1).mono interior_subset)
          (fun τ hτ => by
            have hc := interior_subset hτ
            have hpos_b : 0 < - dotProduct (state20Frame (Z (τ, y)) 0)
                ((g4 (state20Pos (Z (τ, y)))).mulVec (admObserverVec4 g4 (state20Pos (Z (τ, y))))) :=
              lt_of_lt_of_le zero_lt_one (hb_all τ hc).2.2.1
            have hn_p : 0 < admLapse4 g4 (state20Pos (Z (τ, y))) :=
              lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hΛ))
                (W.lapse_bounds _ (hico τ (hseg_ico τ hc)).2.1).2.1
            exact div_nonneg hpos_b.le hn_p.le)
        exact hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      have hqs_le_r : (state20Pos (Z (s, y))) 0 ≤ -r := (hico s hs).2.2
      have hint_le : (∫ t in (-a)..((state20Pos (Z (s, y))) 0), windowDeformationMax4 dev Φ t) ≤
          ∫ t in (-a)..(-r), windowDeformationMax4 dev Φ t := by
        have hi1 : IntervalIntegrable (windowDeformationMax4 dev Φ) volume
            (-a) ((state20Pos (Z (s, y))) 0) :=
          (hH_cont.mono (by
            rw [uIcc_of_le hqs_ge_a]
            exact fun t ht => ⟨by linarith [ht.1], le_trans ht.2 hqs_le_r⟩)).intervalIntegrable
        have hi2 : IntervalIntegrable (windowDeformationMax4 dev Φ) volume
            ((state20Pos (Z (s, y))) 0) (-r) :=
          (hH_cont.mono (by
            rw [uIcc_of_le hqs_le_r]
            exact fun t ht => ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hrem_nn : 0 ≤ ∫ t in ((state20Pos (Z (s, y))) 0)..(-r), windowDeformationMax4 dev Φ t :=
          intervalIntegral.integral_nonneg hqs_le_r fun t ht =>
            hH_nn t ⟨by linarith [ht.1], ht.2⟩
        linarith
      have hb_le_B : - dotProduct (state20Frame (Z (s, y)) 0)
          ((g4 (state20Pos (Z (s, y)))).mulVec (admObserverVec4 g4 (state20Pos (Z (s, y))))) ≤ B_max :=
        le_trans hb_exp (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint_le (by positivity)))
      have horth_s := hZ_orth (s, y) (hico s hs).1
      obtain ⟨_, _, _, hfr_bds⟩ := orthonormal_frame_coord_bounds dev hΛ W (hico s hs).2.1 horth_s
        (lt_of_lt_of_le zero_lt_one hb_ge1)
      refine ⟨⟨(hico s hs).2.1.1, hqs_le_r, (hico s hs).2.1.2.2⟩, fun b μ => ?_⟩
      exact le_trans (hfr_bds b μ) (mul_le_mul_of_nonneg_left hb_le_B (by positivity))
    obtain ⟨n, hn⟩ := hK_cover_compact hC20_cpt hC20_sub
    have hZ_eq_fl : ∀ s ∈ Ico 0 s₁, Z (s, y) = flow n s (initState20 g4 a y) := by
      intro s hs
      have hsn : (s, y) ∈ 𝒟_n n := by
        have hZ_cont_s : ContinuousOn (fun τ => Z (τ, y)) (Icc 0 s) :=
          fun τ hτ => ((hZ_ode (τ, y) (hico τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩).1).hasDerivWithinAt).continuousWithinAt
        have hZ_ici : ∀ t ∈ Ico 0 s,
            HasDerivWithinAt (fun τ => Z (τ, y)) (V_ext n (Z (t, y))) (Ici t) t := by
          intro t ht
          have hd := (hZ_ode (t, y) (hico t ⟨ht.1, lt_trans ht.2 hs.2⟩).1).hasDerivWithinAt (s := Ici t)
          rwa [← hV_eq n (Z (t, y)) (hK_Ueq n (hn (hZ_in_C20 t ⟨ht.1, lt_trans ht.2 hs.2⟩)))] at hd
        have hfl_cont : Continuous (fun t => flow n t (initState20 g4 a y)) :=
          (hflow_cd n).continuous.comp (continuous_id.prodMk continuous_const)
        have heq_fl := ODE_solution_unique (v := fun _ => V_ext n) (fun _ => hv_lip_n n)
          hZ_cont_s hZ_ici hfl_cont.continuousOn
          (fun t _ => (hflow_deriv n t (initState20 g4 a y)).hasDerivWithinAt)
          (by rw [(hZ_zero y hy_adm).2, hflow_zero])
        refine ⟨hy_adm, fun θ => ?_⟩
        have hθs : θ.1 * s ∈ Icc 0 s :=
          ⟨mul_nonneg θ.2.1 hs.1, mul_le_of_le_one_left hs.1 θ.2.2⟩
        have hfl_eq : flow n (θ.1 * s) (initState20 g4 a y) = Z (θ.1 * s, y) := (heq_fl hθs).symm
        dsimp [Z_n]
        rw [hfl_eq]
        exact hK_Ueq n (hn (hZ_in_C20 (θ.1 * s) ⟨hθs.1, lt_of_le_of_lt hθs.2 hs.2⟩))
      exact hZ_eq_on n (s, y) hsn
    have hfl_s₁_in : flow n s₁ (initState20 g4 a y) ∈ C_20 := by
      have hfl_cont : Continuous (fun τ => flow n τ (initState20 g4 a y)) :=
        (hflow_cd n).continuous.comp (continuous_id.prodMk continuous_const)
      have htend : Filter.Tendsto (fun τ => flow n τ (initState20 g4 a y))
          (𝓝[<] s₁) (𝓝 (flow n s₁ (initState20 g4 a y))) :=
        hfl_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev_mem : ∀ᶠ τ in 𝓝[<] s₁, flow n τ (initState20 g4 a y) ∈ C_20 := by
        filter_upwards [Ioo_mem_nhdsLT hs₁] with τ hτ
        rw [← hZ_eq_fl τ ⟨hτ.1.le, hτ.2⟩]
        exact hZ_in_C20 τ ⟨hτ.1.le, hτ.2⟩
      exact hC20_closed.mem_of_tendsto htend hev_mem
    have hs₁_n : (s₁, y) ∈ 𝒟_n n := by
      refine ⟨hy_adm, fun θ => ?_⟩
      dsimp [Z_n]
      by_cases hθ1 : θ.1 = 1
      · rw [hθ1, one_mul]; exact hK_Ueq n (hn hfl_s₁_in)
      · have hθ_lt : θ.1 < 1 := lt_of_le_of_ne θ.2.2 hθ1
        have hθs₁ : θ.1 * s₁ ∈ Ico 0 s₁ :=
          ⟨mul_nonneg θ.2.1 hs₁.le, (mul_lt_iff_lt_one_left hs₁).mpr hθ_lt⟩
        rw [← hZ_eq_fl (θ.1 * s₁) hθs₁]
        exact hK_Ueq n (hn (hZ_in_C20 (θ.1 * s₁) hθs₁))
    have hZ_s₁_eq : Z (s₁, y) = flow n s₁ (initState20 g4 a y) := hZ_eq_on n (s₁, y) hs₁_n
    refine ⟨mem_iUnion.mpr ⟨n, hs₁_n⟩, ?_, ?_⟩
    · rw [hZ_s₁_eq]; exact hKpos_sub hfl_s₁_in.1
    · rw [hZ_s₁_eq]; exact hfl_s₁_in.1.2.1
  exact ⟨𝒟_open, Z, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip⟩


/-! ### 2B. Parallel-Frame Jacobi System, Nondegeneracy, and Uniform `|∇U|_{G_U}` Bounds -/

lemma spatialIdx4_injective : Function.Injective spatialIdx4 := by
  intro i j h
  ext
  have hv := congrArg Fin.val h
  dsimp [spatialIdx4] at hv
  omega

@[simp]
lemma basisVec3_apply_eq (i j : Fin 3) :
    (basisVec3 i) j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec3, EuclideanSpace.single]

@[simp]
lemma basisE4_apply_eq (μ ν : Fin 4) :
    (basisE4 μ) ν = if ν = μ then (1 : ℝ) else 0 := by
  simp [basisE4, EuclideanSpace.single]

lemma hasDerivAt_line_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {y v : E} (hf : HasFDerivAt f f' y) :
    HasDerivAt (fun t : ℝ => f (y + t • v)) (f' v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    rwa [one_smul] at h1
  have hy0 : y = y + (0 : ℝ) • v := by simp
  rw [hy0] at hf
  have hc := hf.comp_hasDerivAt (0 : ℝ) hline
  simpa only [Function.comp_def, zero_smul, add_zero] using hc

/-- Partial spatial directional derivative `(s, y) ↦ fderiv ℝ (fun z => f (s, z)) y v` on an open
subset `O ⊆ ℝ × Vec3` agrees with `(fderiv ℝ f (s, y)) (0, v)` and is `C^∞` on `O` whenever `f`
is `C^∞` on `O`. -/
lemma contDiffOn_spatial_fderiv3_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set (ℝ × Vec3)} (hO : IsOpen O) {f : ℝ × Vec3 → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (v : Vec3) :
    (∀ p ∈ O, fderiv ℝ (fun z => f (p.1, z)) p.2 v = fderiv ℝ f p ((0 : ℝ), v)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (fun z => f (p.1, z)) p.2 v) O := by
  have heq : ∀ p ∈ O, fderiv ℝ (fun z => f (p.1, z)) p.2 v = fderiv ℝ f p ((0 : ℝ), v) := by
    intro p hp
    have hdiff : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun z : Vec3 => f (p.1, z))
        ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 :=
      hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    simpa using DFunLike.congr_fun hcomp.fderiv v
  refine ⟨heq, (contDiffOn_infty.mpr fun m => ?_).congr fun p hp => heq p hp⟩
  intro p hp
  have hf_at : ContDiffAt ℝ ((m + 1 : ℕ)) f p :=
    (hf.contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hfd_at : ContDiffAt ℝ m (fderiv ℝ f) p :=
    hf_at.fderiv_right (m := (m : ℕ)) (by norm_num)
  let ev_v : ((ℝ × Vec3) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F ((0 : ℝ), v)
  exact (ev_v.contDiff.contDiffAt.comp p hfd_at).contDiffWithinAt

/-- Normal geodesic map `E(s, y) = state20Pos (Z (s, y))` on `ℝ × Vec3`. -/
def patchPos4 (Z : ℝ × Vec3 → State20) (p : ℝ × Vec3) : SpacetimePt4 :=
  state20Pos (Z p)

/-- Parallel-transported Lorentzian frame `e_a(s, y) = state20Frame (Z (s, y)) a` (`e_0 = U`). -/
def patchFrame4 (Z : ℝ × Vec3 → State20) (p : ℝ × Vec3) (a : Fin 4) : Fin 4 → ℝ :=
  state20Frame (Z p) a

/-- Spatial geodesic variation vector `V_i(s, y) = ∂_{y^i} E(s, y)` (`i : Fin 3`). -/
def patchVarVec4 (Z : ℝ × Vec3 → State20) (p : ℝ × Vec3) (i : Fin 3) : Fin 4 → ℝ :=
  fun μ => fderiv ℝ (fun z => (patchPos4 Z (p.1, z)) μ) p.2 (basisVec3 i)

/-- Covariant proper-time / variation derivative
`(D_s V_i)^ρ = (D_{y^i} U)^ρ = ∂_{y^i} U^ρ + ∑_{α, σ} Γ^ρ_{α σ}(E) U^α V_i^σ`. -/
def patchCovDerivVar4 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (p : ℝ × Vec3) (i : Fin 3) : Fin 4 → ℝ :=
  fun ρ =>
    fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 ρ) p.2 (basisVec3 i) +
      ∑ α : Fin 4, ∑ σ : Fin 4,
        christoffel4 g4 (patchPos4 Z p) ρ α σ *
          patchFrame4 Z p 0 α * patchVarVec4 Z p i σ

/-- `3 × 3` parallel-frame Jacobi position matrix `J_{A i}(s, y) = g4(e_{A+1}, V_i)`. -/
def patchJacobiJ3 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (p : ℝ × Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun A i =>
    dotProduct (patchFrame4 Z p (spatialIdx4 A))
      ((g4 (patchPos4 Z p)).mulVec (patchVarVec4 Z p i))

/-- `3 × 3` parallel-frame Jacobi velocity matrix `K_{A i}(s, y) = g4(e_{A+1}, D_s V_i)`. -/
def patchJacobiK3 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (p : ℝ × Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun A i =>
    dotProduct (patchFrame4 Z p (spatialIdx4 A))
      ((g4 (patchPos4 Z p)).mulVec (patchCovDerivVar4 g4 Z p i))

/-- `3 × 3` tidal curvature matrix
`R_{A B}(s, y) = ∑_{τ, β, α, σ} R_{τ β α σ}(E) e_{A+1}^τ U^β U^α e_{B+1}^σ`. -/
def patchTidalR3 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (p : ℝ × Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun A B =>
    ∑ τ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
      riemannCov4 g4 (patchPos4 Z p) τ β α σ *
        patchFrame4 Z p (spatialIdx4 A) τ *
        patchFrame4 Z p 0 β *
        patchFrame4 Z p 0 α *
        patchFrame4 Z p (spatialIdx4 B) σ

/-- Synchronous spatial metric block `h'_{i j}(s, y) = g4(E(s, y))(V_i(s, y), V_j(s, y))`. -/
def patchSyncMetric3 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (p : ℝ × Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    dotProduct (patchVarVec4 Z p i) ((g4 (patchPos4 Z p)).mulVec (patchVarVec4 Z p j))

/-- Squared Frobenius norm `∑_{A, B} (M_{A B})²` of a `3 × 3` real matrix. -/
def frobNormSq3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ A : Fin 3, ∑ B : Fin 3, (M A B) ^ 2

lemma frobNormSq3_nonneg (M : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobNormSq3 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq3_mul_le (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq3 (M * N) ≤ frobNormSq3 M * frobNormSq3 N := by
  dsimp [frobNormSq3]
  have hrow : ∀ A B : Fin 3,
      ((M * N) A B) ^ 2 ≤ (∑ C : Fin 3, (M A C) ^ 2) * (∑ C : Fin 3, (N C B) ^ 2) := by
    intro A B
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun C => M A C) (fun C => N C B)
  calc ∑ A : Fin 3, ∑ B : Fin 3, ((M * N) A B) ^ 2
      ≤ ∑ A : Fin 3, ∑ B : Fin 3, (∑ C : Fin 3, (M A C) ^ 2) * (∑ C : Fin 3, (N C B) ^ 2) :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => hrow A B
    _ = (∑ A : Fin 3, ∑ C : Fin 3, (M A C) ^ 2) * (∑ B : Fin 3, ∑ C : Fin 3, (N C B) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ A : Fin 3, ∑ C : Fin 3, (M A C) ^ 2) * (∑ C : Fin 3, ∑ B : Fin 3, (N C B) ^ 2) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun B C => (N C B) ^ 2)]

lemma abs_sum_mul_matrix3_le (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    |∑ A : Fin 3, ∑ B : Fin 3, M A B * N A B| ≤
      Real.sqrt (frobNormSq3 M) * Real.sqrt (frobNormSq3 N) := by
  let fM : Fin 3 × Fin 3 → ℝ := fun x => M x.1 x.2
  let fN : Fin 3 × Fin 3 → ℝ := fun x => N x.1 x.2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) fM fN
  have hsum : (∑ x : Fin 3 × Fin 3, fM x * fN x) = ∑ A : Fin 3, ∑ B : Fin 3, M A B * N A B :=
    Fintype.sum_prod_type _
  have hM : (∑ x : Fin 3 × Fin 3, fM x ^ 2) = frobNormSq3 M := Fintype.sum_prod_type _
  have hN : (∑ x : Fin 3 × Fin 3, fN x ^ 2) = frobNormSq3 N := Fintype.sum_prod_type _
  rw [hsum, hM, hN] at hcs
  have hsq : (∑ A : Fin 3, ∑ B : Fin 3, M A B * N A B) ^ 2 ≤
      (Real.sqrt (frobNormSq3 M) * Real.sqrt (frobNormSq3 N)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobNormSq3_nonneg M), Real.sq_sqrt (frobNormSq3_nonneg N)]
    exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Smoothness (`C^∞` on `𝒟_open`) and `s = 0` anchor slice values for all normal patch fields. -/
lemma patch_smoothness_and_initial {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (a : ℝ)
    {𝒟_open : Set (ℝ × Vec3)} {Z : ℝ × Vec3 → State20}
    (h𝒟_open : IsOpen 𝒟_open)
    (hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open)
    (hZ_zero : ∀ y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W},
      ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 (dev.pullbackMetric Φ) a y)
    (hZ_adm : ∀ p ∈ 𝒟_open, state20Pos (Z p) ∈ windowAdmOpen4 W) :
    let g4 := dev.pullbackMetric Φ
    let Y_adm : Set Vec3 := {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
    ContDiffOn ℝ (⊤ : ℕ∞) (patchPos4 Z) 𝒟_open ∧
    (∀ b μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchFrame4 Z p b μ) 𝒟_open) ∧
    (∀ i : Fin 3, ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchVarVec4 Z p i μ) 𝒟_open) ∧
    (∀ i : Fin 3, ∀ ρ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchCovDerivVar4 g4 Z p i ρ) 𝒟_open) ∧
    (∀ A i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchJacobiJ3 g4 Z p A i) 𝒟_open) ∧
    (∀ A i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchJacobiK3 g4 Z p A i) 𝒟_open) ∧
    (∀ A B : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchTidalR3 g4 Z p A B) 𝒟_open) ∧
    (∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchSyncMetric3 g4 Z p i j) 𝒟_open) ∧
    (∀ y ∈ Y_adm,
      patchPos4 Z (0, y) = mkSpacetimePt4 (-a) y ∧
      (∀ b : Fin 4, patchFrame4 Z (0, y) b = initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y) b) ∧
      (∀ i : Fin 3, patchVarVec4 Z (0, y) i = fun μ => basisE4 (spatialIdx4 i) μ) ∧
      (∀ i : Fin 3, ∀ ρ : Fin 4,
        patchCovDerivVar4 g4 Z (0, y) i ρ =
          covDerivVec4 g4 (admObserverVec4 g4) (mkSpacetimePt4 (-a) y) (spatialIdx4 i) ρ) ∧
      patchSyncMetric3 g4 Z (0, y) = admSpatialBlock4 g4 (mkSpacetimePt4 (-a) y)) := by
  intro g4 Y_adm
  obtain ⟨hU_adm, _, hvac, hg4_cd, hT_cd, _, _⟩ := windowAdmOpen4_props dev W
  have hY_open : IsOpen Y_adm :=
    hU_adm.preimage (contDiff_mkSpacetimePt4_slice (-a)).continuous
  have hpos_cd : ContDiffOn ℝ (⊤ : ℕ∞) (patchPos4 Z) 𝒟_open :=
    state20Pos.contDiff.comp_contDiffOn hZ_cd
  have hpos_comp_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (patchPos4 Z p) μ) 𝒟_open :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hpos_cd
  have hfr_cd : ∀ b μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchFrame4 Z p b μ) 𝒟_open :=
    fun b μ => (state20FrameComp b μ).contDiff.comp_contDiffOn hZ_cd
  have hvar_cd : ∀ i : Fin 3, ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchVarVec4 Z p i μ) 𝒟_open :=
    fun i μ => (contDiffOn_spatial_fderiv3_top h𝒟_open (hpos_comp_cd μ) (basisVec3 i)).2
  have hinv_adm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ α β) (windowAdmOpen4 W) :=
    contDiffOn_inv_matrix4 hg4_cd fun q hq => ne_of_lt (hvac.lorentzian.det_neg q hq)
  have hdg_adm : ∀ γ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => g4 q α β)) (windowAdmOpen4 W) :=
    fun γ α β => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_adm (n := m) ((hg4_cd α β).of_le (by simp)) γ
  have hΓ_adm : ∀ ρ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel4 g4 q ρ α β) (windowAdmOpen4 W) := by
    intro ρ α β
    unfold christoffel4
    refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
    exact (hinv_adm ρ σ).mul (((hdg_adm α β σ).add (hdg_adm β α σ)).sub (hdg_adm σ α β))
  have hdΓ_adm : ∀ γ ρ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => christoffel4 g4 q ρ α β)) (windowAdmOpen4 W) :=
    fun γ ρ α β => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_adm (n := m) ((hΓ_adm ρ α β).of_le (by simp)) γ
  have hR_adm : ∀ τ σ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => riemannCov4 g4 q τ σ α β) (windowAdmOpen4 W) := by
    intro τ σ α β
    unfold riemannCov4 riemann4
    refine ContDiffOn.sum fun ρ _ => (hg4_cd τ ρ).mul ?_
    refine ((hdΓ_adm α ρ β σ).sub (hdΓ_adm β ρ α σ)).add (ContDiffOn.sum fun μ _ => ?_)
    exact ((hΓ_adm ρ α μ).mul (hΓ_adm μ β σ)).sub ((hΓ_adm ρ β μ).mul (hΓ_adm μ α σ))
  have hg_comp : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 (patchPos4 Z p) α β) 𝒟_open :=
    fun α β => (hg4_cd α β).comp hpos_cd hZ_adm
  have hΓ_comp : ∀ ρ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => christoffel4 g4 (patchPos4 Z p) ρ α β) 𝒟_open :=
    fun ρ α β => (hΓ_adm ρ α β).comp hpos_cd hZ_adm
  have hR_comp : ∀ τ σ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => riemannCov4 g4 (patchPos4 Z p) τ σ α β) 𝒟_open :=
    fun τ σ α β => (hR_adm τ σ α β).comp hpos_cd hZ_adm
  have hcov_cd : ∀ i : Fin 3, ∀ ρ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchCovDerivVar4 g4 Z p i ρ) 𝒟_open := by
    intro i ρ
    refine ((contDiffOn_spatial_fderiv3_top h𝒟_open (hfr_cd 0 ρ) (basisVec3 i)).2).add
      (ContDiffOn.sum fun α _ => ContDiffOn.sum fun σ _ => ?_)
    exact ((hΓ_comp ρ α σ).mul (hfr_cd 0 α)).mul (hvar_cd i σ)
  have hJ_cd : ∀ A i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchJacobiJ3 g4 Z p A i) 𝒟_open := by
    intro A i
    have heq : (fun p => patchJacobiJ3 g4 Z p A i) = fun p =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchFrame4 Z p (spatialIdx4 A) μ * g4 (patchPos4 Z p) μ ν * patchVarVec4 Z p i ν := by
      ext p; simp [patchJacobiJ3, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact ((hfr_cd (spatialIdx4 A) μ).mul (hg_comp μ ν)).mul (hvar_cd i ν)
  have hK_cd : ∀ A i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchJacobiK3 g4 Z p A i) 𝒟_open := by
    intro A i
    have heq : (fun p => patchJacobiK3 g4 Z p A i) = fun p =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchFrame4 Z p (spatialIdx4 A) μ * g4 (patchPos4 Z p) μ ν *
            patchCovDerivVar4 g4 Z p i ν := by
      ext p; simp [patchJacobiK3, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact ((hfr_cd (spatialIdx4 A) μ).mul (hg_comp μ ν)).mul (hcov_cd i ν)
  have hR3_cd : ∀ A B : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchTidalR3 g4 Z p A B) 𝒟_open := by
    intro A B
    dsimp only [patchTidalR3, Matrix.of_apply]
    refine ContDiffOn.sum (s := Finset.univ) fun τ _ =>
      ContDiffOn.sum (s := Finset.univ) fun β _ =>
      ContDiffOn.sum (s := Finset.univ) fun α _ =>
      ContDiffOn.sum (s := Finset.univ) fun σ _ => ?_
    exact ((((hR_comp τ β α σ).mul (hfr_cd (spatialIdx4 A) τ)).mul (hfr_cd 0 β)).mul
      (hfr_cd 0 α)).mul (hfr_cd (spatialIdx4 B) σ)
  have hsync_cd : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchSyncMetric3 g4 Z p i j) 𝒟_open := by
    intro i j
    have heq : (fun p => patchSyncMetric3 g4 Z p i j) = fun p =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchVarVec4 Z p i μ * g4 (patchPos4 Z p) μ ν * patchVarVec4 Z p j ν := by
      ext p; simp [patchSyncMetric3, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact ((hvar_cd i μ).mul (hg_comp μ ν)).mul (hvar_cd j ν)
  refine ⟨hpos_cd, hfr_cd, hvar_cd, hcov_cd, hJ_cd, hK_cd, hR3_cd, hsync_cd, ?_⟩
  intro y hy
  have hp0 : patchPos4 Z (0, y) = mkSpacetimePt4 (-a) y := by
    dsimp [patchPos4]; rw [(hZ_zero y hy).2]; dsimp [initState20]; exact state20Pos_mkState20 _ _
  have hfr0 : ∀ b : Fin 4, patchFrame4 Z (0, y) b = initLorentzFrame4 g4 (mkSpacetimePt4 (-a) y) b := by
    intro b; ext μ; dsimp [patchFrame4]; rw [(hZ_zero y hy).2]; dsimp [initState20]
    exact state20Frame_mkState20 _ _ b μ
  let L_slice : Vec3 →L[ℝ] SpacetimePt4 :=
    ∑ j : Fin 3, (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).smulRight (basisE4 (spatialIdx4 j))
  have hL_basis : ∀ i : Fin 3, L_slice (basisVec3 i) = basisE4 (spatialIdx4 i) := by
    intro i
    dsimp [L_slice]
    rw [_root_.sum_apply, Finset.sum_eq_single i]
    · have hproj : (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (basisVec3 i) = 1 := by
        change (basisVec3 i) i = 1; simp
      rw [ContinuousLinearMap.smulRight_apply, hproj, one_smul]
    · intro j _ hne
      have hproj : (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (basisVec3 i) = 0 := by
        change (basisVec3 i) j = 0; simp [hne]
      rw [ContinuousLinearMap.smulRight_apply, hproj, zero_smul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hmk_fderiv : HasFDerivAt (mkSpacetimePt4 (-a)) L_slice y := by
    have hrewrite : mkSpacetimePt4 (-a) = fun z : Vec3 => (-a) • basisE4 0 + L_slice z := by
      funext z
      apply PiLp.ext
      intro μ
      rw [PiLp.add_apply]
      change (mkSpacetimePt4 (-a) z) μ =
        ((-a) • basisE4 0) μ +
          ((∑ j : Fin 3, (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).smulRight
            (basisE4 (spatialIdx4 j))) z) μ
      rw [_root_.sum_apply, piLp_sum_apply]
      by_cases hμ : μ = 0
      · subst hμ
        rw [Finset.sum_eq_zero]
        · simp [PiLp.smul_apply]
        · intro i _
          simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, (spatialIdx4_ne_zero i).symm]
      · have hpos : 0 < μ.val := Nat.pos_of_ne_zero fun h => hμ (Fin.ext h)
        let j : Fin 3 := ⟨μ.val - 1, by omega⟩
        have hμj : μ = spatialIdx4 j := by ext; dsimp [j, spatialIdx4]; omega
        rw [hμj, Finset.sum_eq_single j]
        · simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply]
          rfl
        · intro i _ hne
          have hij : spatialIdx4 j ≠ spatialIdx4 i := fun h => hne (spatialIdx4_injective h).symm
          simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hrewrite]
    exact L_slice.hasFDerivAt.const_add ((-a) • basisE4 0)
  have hvar0 : ∀ i : Fin 3, patchVarVec4 Z (0, y) i = fun μ => basisE4 (spatialIdx4 i) μ := by
    intro i; ext μ
    have hev : (fun z : Vec3 => (patchPos4 Z (0, z)) μ) =ᶠ[nhds y]
        (fun z : Vec3 => (mkSpacetimePt4 (-a) z) μ) := by
      filter_upwards [hY_open.mem_nhds hy] with z hz
      dsimp [patchPos4]; rw [(hZ_zero z hz).2]; dsimp [initState20]; rw [state20Pos_mkState20]
    have hfd : HasFDerivAt (fun z : Vec3 => (mkSpacetimePt4 (-a) z) μ)
        ((coordCLM4 μ).comp L_slice) y :=
      (coordCLM4 μ).hasFDerivAt.comp y hmk_fderiv
    dsimp [patchVarVec4]
    rw [(hfd.congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply, hL_basis i]
    rfl
  have hcov0 : ∀ i : Fin 3, ∀ ρ : Fin 4,
      patchCovDerivVar4 g4 Z (0, y) i ρ =
        covDerivVec4 g4 (admObserverVec4 g4) (mkSpacetimePt4 (-a) y) (spatialIdx4 i) ρ := by
    intro i ρ
    let p₀ := mkSpacetimePt4 (-a) y
    have hev : (fun z : Vec3 => patchFrame4 Z (0, z) 0 ρ) =ᶠ[nhds y]
        (fun z : Vec3 => admObserverVec4 g4 (mkSpacetimePt4 (-a) z) ρ) := by
      filter_upwards [hY_open.mem_nhds hy] with z hz
      dsimp [patchFrame4]; rw [(hZ_zero z hz).2]; dsimp [initState20]
      rw [state20Frame_mkState20]; rfl
    have hT_diff : DifferentiableAt ℝ (fun q => admObserverVec4 g4 q ρ) p₀ :=
      differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl ((hT_cd ρ).of_le (by simp)) hy
    have hcomp : HasFDerivAt (fun z : Vec3 => admObserverVec4 g4 (mkSpacetimePt4 (-a) z) ρ)
        ((fderiv ℝ (fun q => admObserverVec4 g4 q ρ) p₀).comp L_slice) y :=
      show HasFDerivAt ((fun q => admObserverVec4 g4 q ρ) ∘ mkSpacetimePt4 (-a)) _ y from
        HasFDerivAt.comp y hT_diff.hasFDerivAt hmk_fderiv
    have hfd_val : fderiv ℝ (fun z => patchFrame4 Z (0, z) 0 ρ) y (basisVec3 i) =
        pderivE4 (spatialIdx4 i) (fun q => admObserverVec4 g4 q ρ) p₀ := by
      rw [(hcomp.congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply, hL_basis i]
      rfl
    dsimp [patchCovDerivVar4, covDerivVec4]
    rw [hfd_val, hp0, hfr0 0, initLorentzFrame4_zero, hvar0 i]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single (spatialIdx4 i)]
    · simp only [basisE4_apply_eq, ↓reduceIte, mul_one]
      rw [christoffel4_symm hU_adm hvac.lorentzian hy ρ α (spatialIdx4 i)]
    · intro σ _ hne
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsync0 : patchSyncMetric3 g4 Z (0, y) = admSpatialBlock4 g4 (mkSpacetimePt4 (-a) y) := by
    ext i j
    dsimp only [patchSyncMetric3, admSpatialBlock4, Matrix.of_apply]
    rw [hp0, hvar0 i, hvar0 j]
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_eq_single (spatialIdx4 i)]
    · simp only [basisE4_apply_eq, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (spatialIdx4 j)]
      · simp
      · intro ν _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro μ _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨hp0, hfr0, hvar0, hcov0, hsync0⟩
/-- **Gauss's Lemma (`g4(V_i, U) = 0`) and Exact Parallel-Frame Jacobi ODE (`∂_s J = K`,
`∂_s K = R * J`) on `𝒟_open`**:
Along the canonical `C^∞` geodesic + parallel-frame patch `(𝒟_open, Z)`:
1. `∂_s (V_i^ρ) = ∂_{y^i} (U^ρ)` (`D_s V_i = D_{y^i} U`);
2. `g4(D_s V_i, U) = 0` and `g4(V_i, U) = 0` everywhere on `𝒟_open`;
3. `V_i^μ = ∑ B : Fin 3, J_{B i} * e_{B+1}^μ` and `h'_{i j} = (Jᵀ * J)_{i j}`;
4. `HasDerivAt (fun τ => J (τ, y) A i) (K (s, y) A i) s` and
   `HasDerivAt (fun τ => K (τ, y) A i) ((R_mat (s, y) * J (s, y)) A i) s`. -/
theorem patch_gauss_and_jacobi_ode {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (a : ℝ)
    {𝒟_open : Set (ℝ × Vec3)} {Z : ℝ × Vec3 → State20}
    (h𝒟_open : IsOpen 𝒟_open)
    (hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open)
    (hZ_zero : ∀ y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W},
      ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 (dev.pullbackMetric Φ) a y)
    (hZ_star : ∀ p ∈ 𝒟_open,
      p.2 ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W} ∧
      state20Pos (Z p) ∈ windowAdmOpen4 W ∧
      ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → (θ * p.1, p.2) ∈ 𝒟_open)
    (hZ_ode : ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 (dev.pullbackMetric Φ) (Z p)) p.1)
    (hZ_orth : ∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
      dotProduct (state20Frame (Z p) b)
        (((dev.pullbackMetric Φ) (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
        minkowskiMetric4 (state20Pos (Z p)) b c) :
    let g4 := dev.pullbackMetric Φ
    (∀ p ∈ 𝒟_open, ∀ i : Fin 3, ∀ ρ : Fin 4,
      HasDerivAt (fun τ => patchVarVec4 Z (τ, p.2) i ρ)
        (fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 ρ) p.2 (basisVec3 i)) p.1) ∧
    (∀ p ∈ 𝒟_open, ∀ i : Fin 3,
      dotProduct (patchCovDerivVar4 g4 Z p i)
        ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) = 0) ∧
    (∀ p ∈ 𝒟_open, ∀ i : Fin 3,
      dotProduct (patchVarVec4 Z p i)
        ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) = 0) ∧
    (∀ p ∈ 𝒟_open, ∀ i : Fin 3, ∀ μ : Fin 4,
      patchVarVec4 Z p i μ =
        ∑ B : Fin 3, patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) μ) ∧
    (∀ p ∈ 𝒟_open, patchSyncMetric3 g4 Z p = (patchJacobiJ3 g4 Z p)ᵀ * patchJacobiJ3 g4 Z p) ∧
    (∀ p ∈ 𝒟_open, ∀ A i : Fin 3,
      HasDerivAt (fun τ => patchJacobiJ3 g4 Z (τ, p.2) A i) (patchJacobiK3 g4 Z p A i) p.1) ∧
    (∀ p ∈ 𝒟_open, ∀ A i : Fin 3,
      HasDerivAt (fun τ => patchJacobiK3 g4 Z (τ, p.2) A i)
        ((patchTidalR3 g4 Z p * patchJacobiJ3 g4 Z p) A i) p.1) := by
  intro g4
  obtain ⟨hU_adm, _, hvac, hg4_cd, _, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hZ_adm : ∀ p ∈ 𝒟_open, state20Pos (Z p) ∈ windowAdmOpen4 W := fun p hp => (hZ_star p hp).2.1
  obtain ⟨hpos_cd, hfr_cd, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W a h𝒟_open hZ_cd hZ_zero hZ_adm
  have hinv_adm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ α β) (windowAdmOpen4 W) :=
    contDiffOn_inv_matrix4 hg4_cd fun q hq => ne_of_lt (hvac.lorentzian.det_neg q hq)
  have hdg_adm : ∀ γ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => g4 q α β)) (windowAdmOpen4 W) :=
    fun γ α β => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_adm (n := m) ((hg4_cd α β).of_le (by simp)) γ
  have hΓ_adm : ∀ ρ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel4 g4 q ρ α β) (windowAdmOpen4 W) := by
    intro ρ α β
    unfold christoffel4
    refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
    exact (hinv_adm ρ σ).mul (((hdg_adm α β σ).add (hdg_adm β α σ)).sub (hdg_adm σ α β))
  have hpos_s : ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => patchPos4 Z (τ, p.2))
        (∑ ν : Fin 4, patchFrame4 Z p 0 ν • basisE4 ν) p.1 := by
    intro p hp
    have hd := state20Pos.hasFDerivAt.comp_hasDerivAt p.1 (hZ_ode p hp)
    have hval : state20Pos (geodesicFrameSpray20 g4 (Z p)) =
        ∑ ν : Fin 4, patchFrame4 Z p 0 ν • basisE4 ν := by
      dsimp [geodesicFrameSpray20, patchFrame4]
      exact state20Pos_mkState20 _ _
    rwa [hval] at hd
  have hpos_comp_s : ∀ p ∈ 𝒟_open, ∀ μ : Fin 4,
      HasDerivAt (fun τ => (patchPos4 Z (τ, p.2)) μ) (patchFrame4 Z p 0 μ) p.1 := by
    intro p hp μ
    have hd := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt p.1 (hpos_s p hp)
    have hval : (coordCLM4 μ) (∑ ν : Fin 4, patchFrame4 Z p 0 ν • basisE4 ν) =
        patchFrame4 Z p 0 μ := by
      change (∑ ν : Fin 4, patchFrame4 Z p 0 ν • basisE4 ν) μ = patchFrame4 Z p 0 μ
      rw [piLp_sum_apply, Finset.sum_eq_single μ]
      · simp [PiLp.smul_apply]
      · intro ν _ hne; simp [PiLp.smul_apply, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    rwa [hval] at hd
  have hfr_s : ∀ p ∈ 𝒟_open, ∀ b μ : Fin 4,
      HasDerivAt (fun τ => patchFrame4 Z (τ, p.2) b μ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 Z p) μ α β *
              patchFrame4 Z p 0 α * patchFrame4 Z p b β) p.1 := by
    intro p hp b μ
    have hd := (state20FrameComp b μ).hasFDerivAt.comp_hasDerivAt p.1 (hZ_ode p hp)
    have hval : (state20FrameComp b μ) (geodesicFrameSpray20 g4 (Z p)) =
        - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 Z p) μ α β *
              patchFrame4 Z p 0 α * patchFrame4 Z p b β := by
      change state20Frame (geodesicFrameSpray20 g4 (Z p)) b μ = _
      dsimp [geodesicFrameSpray20, patchPos4, patchFrame4]
      exact state20Frame_mkState20 _ _ b μ
    rwa [hval] at hd
  -- Reusable parallel-frame covariant differentiation rule for `g4(e_b, W_vec)` along `τ`.
  have hinner_s : ∀ {p : ℝ × Vec3} (_hp : p ∈ 𝒟_open) (b : Fin 4)
      {W_vec : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ}
      (_hdW : ∀ ν : Fin 4, HasDerivAt (fun τ => W_vec τ ν) (dW ν) p.1),
      HasDerivAt
        (fun τ => dotProduct (patchFrame4 Z (τ, p.2) b)
          ((g4 (patchPos4 Z (τ, p.2))).mulVec (W_vec τ)))
        (dotProduct (patchFrame4 Z p b)
          ((g4 (patchPos4 Z p)).mulVec
            (fun ν => dW ν + ∑ α : Fin 4, ∑ σ : Fin 4,
              christoffel4 g4 (patchPos4 Z p) ν α σ *
                patchFrame4 Z p 0 α * W_vec p.1 σ))) p.1 := by
    intro p hp b W_vec dW hdW
    let q := patchPos4 Z p
    have hq_adm : q ∈ windowAdmOpen4 W := hZ_adm p hp
    have hsym_q : ∀ μ ν : Fin 4, g4 q μ ν = g4 q ν μ := fun μ ν =>
      congrFun (congrFun (hvac.lorentzian.symm q hq_adm).eq ν) μ
    have hg_s : ∀ μ ν : Fin 4,
        HasDerivAt (fun τ => g4 (patchPos4 Z (τ, p.2)) μ ν)
          (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * patchFrame4 Z p 0 α) p.1 := by
      intro μ ν
      have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
        ((hg4_cd μ ν).of_le (by simp)) hq_adm
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt p.1 (hpos_s p hp)
      have hval : (fderiv ℝ (fun r => g4 r μ ν) q)
            (∑ α : Fin 4, patchFrame4 Z p 0 α • basisE4 α) =
          ∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * patchFrame4 Z p 0 α := by
        rw [map_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hcomp
    have hfn_eq : (fun τ => dotProduct (patchFrame4 Z (τ, p.2) b)
          ((g4 (patchPos4 Z (τ, p.2))).mulVec (W_vec τ))) =
        fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchFrame4 Z (τ, p.2) b μ * g4 (patchPos4 Z (τ, p.2)) μ ν * W_vec τ ν := by
      ext τ; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hfn_eq]
    have hd_raw : HasDerivAt
        (fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchFrame4 Z (τ, p.2) b μ * g4 (patchPos4 Z (τ, p.2)) μ ν * W_vec τ ν)
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((- ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 g4 q μ α β * patchFrame4 Z p 0 α * patchFrame4 Z p b β) *
              g4 q μ ν +
            patchFrame4 Z p b μ *
              (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * patchFrame4 Z p 0 α)) *
            W_vec p.1 ν +
           (patchFrame4 Z p b μ * g4 q μ ν) * dW ν)) p.1 := by
      refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
      exact ((hfr_s p hp b μ).mul (hg_s μ ν)).mul (hdW ν)
    refine hd_raw.congr_deriv ?_
    have hcompat : ∀ α μ ν : Fin 4, pderivE4 α (fun r => g4 r μ ν) q =
        (∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ α μ) +
        (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ α ν) :=
      fun α μ ν => pderivE4_g4_eq_christoffel4 hU_adm hvac.lorentzian hq_adm α μ ν
    let eb : Fin 4 → ℝ := patchFrame4 Z p b
    let U0 : Fin 4 → ℝ := patchFrame4 Z p 0
    let W0 : Fin 4 → ℝ := W_vec p.1
    let Gq : Fin 4 → Fin 4 → ℝ := fun μ ν => g4 q μ ν
    let Gam : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β => christoffel4 g4 q ρ α β
    have hGq_sym : ∀ μ ν : Fin 4, Gq μ ν = Gq ν μ := hsym_q
    have hrhs_eq : dotProduct eb ((g4 q).mulVec (fun ν => dW ν + ∑ α : Fin 4, ∑ σ : Fin 4,
          Gam ν α σ * U0 α * W0 σ)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, eb μ * Gq μ ν * dW ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
          eb μ * Gq μ ν * Gam ν α σ * U0 α * W0 σ) := by
      simp only [dotProduct, Matrix.mulVec]
      change (∑ μ : Fin 4, eb μ * ∑ ν : Fin 4, Gq μ ν *
          (dW ν + ∑ α : Fin 4, ∑ σ : Fin 4, Gam ν α σ * U0 α * W0 σ)) = _
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring)
        (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => by ring)
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        (((- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β) * Gq μ ν +
          eb μ * (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * U0 α)) * W0 ν +
         (eb μ * Gq μ ν) * dW ν)) =
      dotProduct eb ((g4 q).mulVec (fun ν => dW ν + ∑ α : Fin 4, ∑ σ : Fin 4,
        Gam ν α σ * U0 α * W0 σ))
    rw [hrhs_eq]
    simp_rw [hcompat]
    have hlhs_eq :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β) * Gq μ ν +
            eb μ * (∑ α : Fin 4,
              ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ α μ) + (∑ ρ : Fin 4, Gq μ ρ * Gam ρ α ν)) * U0 α)) *
            W0 ν +
           (eb μ * Gq μ ν) * dW ν)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, eb μ * Gq μ ν * dW ν) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
          eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
          eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν) := by
      have hpt : ∀ μ ν : Fin 4,
          (((- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β) * Gq μ ν +
            eb μ * (∑ α : Fin 4,
              ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ α μ) + (∑ ρ : Fin 4, Gq μ ρ * Gam ρ α ν)) * U0 α)) *
            W0 ν +
           (eb μ * Gq μ ν) * dW ν) =
          ((eb μ * Gq μ ν * dW ν -
            ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) +
            ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν) +
            ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν := by
        intro μ ν
        simp only [add_mul, mul_add, neg_mul, Finset.sum_mul, Finset.mul_sum,
          Finset.sum_add_distrib]
        have hs1 : (- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) =
            - (∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) := rfl
        have hs2 : (∑ x : Fin 4, ∑ x_1 : Fin 4, eb μ * (Gq ν x_1 * Gam x_1 x μ * U0 x) * W0 ν) =
            ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by ring
        have hs3 : (∑ x : Fin 4, ∑ x_1 : Fin 4, eb μ * (Gq μ x_1 * Gam x_1 x ν * U0 x) * W0 ν) =
            ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by ring
        rw [hs2, hs3]
        ring
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hlhs_eq]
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
            rw [hGq_sym ν ρ]; ring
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
    rw [hcancel1, hcancel2]; ring
  -- 1. `∂_s (V_i^ρ) = ∂_{y^i} (U^ρ)` via `mixed_deriv_s_y3`.
  have hvar_s : ∀ p ∈ 𝒟_open, ∀ i : Fin 3, ∀ ρ : Fin 4,
      HasDerivAt (fun τ => patchVarVec4 Z (τ, p.2) i ρ)
        (fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 ρ) p.2 (basisVec3 i)) p.1 := by
    intro p hp i ρ
    have hpos_ρ_cd : ContDiffOn ℝ 2 (fun q => (patchPos4 Z q) ρ) 𝒟_open :=
      ((coordCLM4 ρ).contDiff.comp_contDiffOn hpos_cd).of_le (by simp)
    have hmix := mixed_deriv_s_y3 h𝒟_open hpos_ρ_cd (v := basisVec3 i)
      (show (p.1, p.2) ∈ 𝒟_open by simpa using hp)
    have hev_z : (fun z : Vec3 => deriv (fun τ => (patchPos4 Z (τ, z)) ρ) p.1) =ᶠ[nhds p.2]
        (fun z : Vec3 => patchFrame4 Z (p.1, z) 0 ρ) := by
      have hmem : (fun z : Vec3 => (p.1, z)) ⁻¹' 𝒟_open ∈ nhds p.2 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (h𝒟_open.mem_nhds (by simpa using hp))
      filter_upwards [hmem] with z hz
      exact (hpos_comp_s (p.1, z) hz ρ).deriv
    rwa [hev_z.fderiv_eq] at hmix
  -- 2. `g4(D_s V_i, U) = 0` everywhere on `𝒟_open` by differentiating `g4(U, U) = -1` in `y`.
  have hcov_orth_U : ∀ p ∈ 𝒟_open, ∀ i : Fin 3,
      dotProduct (patchCovDerivVar4 g4 Z p i)
        ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) = 0 := by
    intro p hp i
    let q := patchPos4 Z p
    have hq_adm : q ∈ windowAdmOpen4 W := hZ_adm p hp
    have hsym_q : ∀ μ ν : Fin 4, g4 q μ ν = g4 q ν μ := fun μ ν =>
      congrFun (congrFun (hvac.lorentzian.symm q hq_adm).eq ν) μ
    have hconst_z : (fun z : Vec3 =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (patchPos4 Z (p.1, z)) μ ν *
            patchFrame4 Z (p.1, z) 0 μ * patchFrame4 Z (p.1, z) 0 ν) =ᶠ[nhds p.2]
        (fun _ : Vec3 => (-1 : ℝ)) := by
      have hmem : (fun z : Vec3 => (p.1, z)) ⁻¹' 𝒟_open ∈ nhds p.2 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (h𝒟_open.mem_nhds (by simpa using hp))
      filter_upwards [hmem] with z hz
      have horth00 := hZ_orth (p.1, z) hz 0 0
      dsimp only [patchPos4, patchFrame4]
      simp only [dotProduct, Matrix.mulVec, minkowskiMetric4, Matrix.diagonal_apply,
        ↓reduceIte] at horth00
      rw [← horth00]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    have hpos_z_fd : HasFDerivAt (fun z : Vec3 => patchPos4 Z (p.1, z))
        ((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 := by
      have hd : DifferentiableAt ℝ (patchPos4 Z) (p.1, p.2) :=
        (hpos_cd.contDiffAt (h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
      exact (show HasFDerivAt ((patchPos4 Z) ∘ Prod.mk p.1) _ p.2 from
        HasFDerivAt.comp p.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2))
    have hpos_z_vi : ((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
        (basisVec3 i) = ∑ σ : Fin 4, patchVarVec4 Z p i σ • basisE4 σ := by
      apply PiLp.ext
      intro σ
      rw [piLp_sum_apply, Finset.sum_eq_single σ]
      · simp only [PiLp.smul_apply, basisE4_apply_eq, ↓reduceIte, smul_eq_mul, mul_one]
        have h1 := (contDiffOn_spatial_fderiv3_top h𝒟_open
          ((coordCLM4 σ).contDiff.comp_contDiffOn hpos_cd) (basisVec3 i)).1 p hp
        have hd : DifferentiableAt ℝ (patchPos4 Z) p :=
          (hpos_cd.contDiffAt (h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
        have h2 := DFunLike.congr_fun
          (((coordCLM4 σ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv) (0, basisVec3 i)
        dsimp only [patchVarVec4]
        exact (h1.trans h2).symm
      · intro τ _ hne; simp [PiLp.smul_apply, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ σ)).elim
    have hg_z_fd : ∀ μ ν : Fin 4,
        (fderiv ℝ (fun z : Vec3 => g4 (patchPos4 Z (p.1, z)) μ ν) p.2) (basisVec3 i) =
          ∑ σ : Fin 4, pderivE4 σ (fun r => g4 r μ ν) q * patchVarVec4 Z p i σ := by
      intro μ ν
      have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
        ((hg4_cd μ ν).of_le (by simp)) hq_adm
      have hcomp := (hdiff.hasFDerivAt.comp p.2 hpos_z_fd).fderiv
      have h1 := DFunLike.congr_fun hcomp (basisVec3 i)
      change (fderiv ℝ (fun z : Vec3 => g4 (patchPos4 Z (p.1, z)) μ ν) p.2) (basisVec3 i) =
        (fderiv ℝ (fun r => g4 r μ ν) q)
          (((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) (basisVec3 i)) at h1
      rw [h1, hpos_z_vi, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hU_line : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 μ)
          (fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 μ) p.2 (basisVec3 i)) 0 := by
      intro μ
      have hd : DifferentiableAt ℝ (fun r => patchFrame4 Z r 0 μ) (p.1, p.2) :=
        ((hfr_cd 0 μ).contDiffAt (h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun z : Vec3 => patchFrame4 Z (p.1, z) 0 μ)
          ((fderiv ℝ (fun r => patchFrame4 Z r 0 μ) (p.1, p.2)).comp
            (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 :=
        show HasFDerivAt ((fun r => patchFrame4 Z r 0 μ) ∘ Prod.mk p.1) _ p.2 from
          HasFDerivAt.comp p.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
      rw [hfd.fderiv]
      exact hasDerivAt_line_of_hasFDerivAt hfd
    have hg_line : ∀ μ ν : Fin 4,
        HasDerivAt (fun t : ℝ => g4 (patchPos4 Z (p.1, p.2 + t • basisVec3 i)) μ ν)
          (∑ σ : Fin 4, pderivE4 σ (fun r => g4 r μ ν) q * patchVarVec4 Z p i σ) 0 := by
      intro μ ν
      have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
        ((hg4_cd μ ν).of_le (by simp)) hq_adm
      have hfd : HasFDerivAt (fun z : Vec3 => g4 (patchPos4 Z (p.1, z)) μ ν)
          ((fderiv ℝ (fun r => g4 r μ ν) q).comp
            ((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))) p.2 :=
        show HasFDerivAt ((fun r => g4 r μ ν) ∘ fun z => patchPos4 Z (p.1, z)) _ p.2 from
          HasFDerivAt.comp p.2 hdiff.hasFDerivAt hpos_z_fd
      have hval := DFunLike.congr_fun hfd.fderiv (basisVec3 i)
      rw [← hg_z_fd μ ν, hval]
      exact hasDerivAt_line_of_hasFDerivAt hfd
    have hsum_line : HasDerivAt
        (fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (patchPos4 Z (p.1, p.2 + t • basisVec3 i)) μ ν *
            patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 μ *
            patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 ν)
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((((∑ σ : Fin 4, pderivE4 σ (fun r => g4 r μ ν) q * patchVarVec4 Z p i σ) *
                patchFrame4 Z p 0 μ +
              g4 q μ ν *
                fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 μ) p.2 (basisVec3 i)) *
              patchFrame4 Z p 0 ν) +
            (g4 q μ ν * patchFrame4 Z p 0 μ) *
              fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 ν) p.2 (basisVec3 i))) 0 := by
      refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
      have h1 := ((hg_line μ ν).mul (hU_line μ)).mul (hU_line ν)
      simp only [Pi.mul_def, zero_smul, add_zero] at h1
      exact h1
    have hconst_line : HasDerivAt
        (fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (patchPos4 Z (p.1, p.2 + t • basisVec3 i)) μ ν *
            patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 μ *
            patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 ν) 0 0 := by
      have hcont0 : ContinuousAt (fun t : ℝ => p.2 + t • basisVec3 i) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hlim : Filter.Tendsto (fun t : ℝ => p.2 + t • basisVec3 i) (nhds 0) (nhds p.2) := by
        simpa only [zero_smul, add_zero] using hcont0.tendsto
      have hev0 :
          (fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
            g4 (patchPos4 Z (p.1, p.2 + t • basisVec3 i)) μ ν *
              patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 μ *
              patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 ν) =ᶠ[nhds 0]
          (fun _ : ℝ => (-1 : ℝ)) :=
        hlim.eventually hconst_z
      exact (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq hev0
    have hzero_fd := hsum_line.unique hconst_line
    have hcompat : ∀ σ μ ν : Fin 4, pderivE4 σ (fun r => g4 r μ ν) q =
        (∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ σ μ) +
        (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ σ ν) :=
      fun σ μ ν => pderivE4_g4_eq_christoffel4 hU_adm hvac.lorentzian hq_adm σ μ ν
    have hΓ_sym : ∀ ρ σ μ : Fin 4, christoffel4 g4 q ρ σ μ = christoffel4 g4 q ρ μ σ :=
      fun ρ σ μ => christoffel4_symm hU_adm hvac.lorentzian hq_adm ρ σ μ
    simp_rw [hcompat] at hzero_fd
    let dU : Fin 4 → ℝ := fun μ => fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 μ) p.2 (basisVec3 i)
    let U0 : Fin 4 → ℝ := patchFrame4 Z p 0
    let Vi : Fin 4 → ℝ := patchVarVec4 Z p i
    let Gq : Fin 4 → Fin 4 → ℝ := fun μ ν => g4 q μ ν
    let Gam : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β => christoffel4 g4 q ρ α β
    have hGq_sym : ∀ μ ν : Fin 4, Gq μ ν = Gq ν μ := hsym_q
    have hGam_sym : ∀ ρ σ μ : Fin 4, Gam ρ σ μ = Gam ρ μ σ := hΓ_sym
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
      ((((∑ σ : Fin 4, ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ σ μ) +
            (∑ ρ : Fin 4, Gq μ ρ * Gam ρ σ ν)) * Vi σ) * U0 μ +
          Gq μ ν * dU μ) * U0 ν) +
        (Gq μ ν * U0 μ) * dU ν)) = 0 at hzero_fd
    have hdouble :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((((∑ σ : Fin 4, ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ σ μ) +
                (∑ ρ : Fin 4, Gq μ ρ * Gam ρ σ ν)) * Vi σ) * U0 μ +
              Gq μ ν * dU μ) * U0 ν) +
            (Gq μ ν * U0 μ) * dU ν)) =
        2 * dotProduct (patchCovDerivVar4 g4 Z p i) ((g4 q).mulVec U0) := by
      have hsplit_lhs :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            ((((∑ σ : Fin 4, ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ σ μ) +
                  (∑ ρ : Fin 4, Gq μ ρ * Gam ρ σ ν)) * Vi σ) * U0 μ +
                Gq μ ν * dU μ) * U0 ν) +
              (Gq μ ν * U0 μ) * dU ν)) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, Gq μ ν * dU μ * U0 ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, Gq μ ν * U0 μ * dU ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            Gq ν ρ * Gam ρ σ μ * Vi σ * U0 μ * U0 ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            Gq μ ρ * Gam ρ σ ν * Vi σ * U0 μ * U0 ν) := by
        have hpt : ∀ μ ν : Fin 4,
            ((((∑ σ : Fin 4, ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ σ μ) +
                  (∑ ρ : Fin 4, Gq μ ρ * Gam ρ σ ν)) * Vi σ) * U0 μ +
                Gq μ ν * dU μ) * U0 ν) +
              (Gq μ ν * U0 μ) * dU ν) =
            ((Gq μ ν * dU μ * U0 ν + Gq μ ν * U0 μ * dU ν) +
              ∑ σ : Fin 4, ∑ ρ : Fin 4, Gq ν ρ * Gam ρ σ μ * Vi σ * U0 μ * U0 ν) +
              ∑ σ : Fin 4, ∑ ρ : Fin 4, Gq μ ρ * Gam ρ σ ν * Vi σ * U0 μ * U0 ν := by
          intro μ ν
          simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
          ring
        simp only [hpt, Finset.sum_add_distrib]
      have hsym_dU :
          (∑ μ : Fin 4, ∑ ν : Fin 4, Gq μ ν * U0 μ * dU ν) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, Gq μ ν * dU μ * U0 ν) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
        rw [hGq_sym μ ν]; ring
      have hsym_G1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            Gq ν ρ * Gam ρ σ μ * Vi σ * U0 μ * U0 ν) =
          (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            Gq ρ ν * Gam ρ α σ * U0 α * Vi σ * U0 ν) := by
        calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
                Gq ν ρ * Gam ρ σ μ * Vi σ * U0 μ * U0 ν)
            = ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
                Gq ν ρ * Gam ρ σ μ * Vi σ * U0 μ * U0 ν := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
                Gq ν ρ * Gam ρ σ μ * Vi σ * U0 μ * U0 ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
                Gq ρ ν * Gam ρ μ σ * U0 μ * Vi σ * U0 ν := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
                Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
              rw [hGq_sym ν ρ, hGam_sym ρ σ μ]; ring
      have hsym_G2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            Gq μ ρ * Gam ρ σ ν * Vi σ * U0 μ * U0 ν) =
          (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            Gq ρ μ * Gam ρ α σ * U0 α * Vi σ * U0 μ) := by
        rw [Finset.sum_comm]
        refine Eq.trans ?_ hsym_G1
        exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by ring
      have hrhs_exp :
          dotProduct (patchCovDerivVar4 g4 Z p i) ((g4 q).mulVec U0) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, Gq μ ν * dU μ * U0 ν) +
          (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            Gq ρ ν * Gam ρ α σ * U0 α * Vi σ * U0 ν) := by
        simp only [dotProduct, Matrix.mulVec]
        change (∑ ρ : Fin 4, (dU ρ + ∑ α : Fin 4, ∑ σ : Fin 4, Gam ρ α σ * U0 α * Vi σ) *
          ∑ ν : Fin 4, Gq ρ ν * U0 ν) = _
        simp only [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring)
          (Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => by ring)
      rw [hsplit_lhs, hsym_dU, hsym_G1, hsym_G2, hrhs_exp]; ring
    linarith
  -- 3. Gauss's Lemma: `g4(V_i, U) = 0` everywhere on `𝒟_open` via star-shaped segment `θ ∈ [0, 1]`.
  have hvar_orth_U : ∀ p ∈ 𝒟_open, ∀ i : Fin 3,
      dotProduct (patchVarVec4 Z p i)
        ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) = 0 := by
    intro p hp i
    let φ : ℝ → ℝ := fun θ =>
      dotProduct (patchFrame4 Z (θ * p.1, p.2) 0)
        ((g4 (patchPos4 Z (θ * p.1, p.2))).mulVec (patchVarVec4 Z (θ * p.1, p.2) i))
    have hφ_deriv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt φ 0 θ := by
      intro θ hθ
      have hpθ : (θ * p.1, p.2) ∈ 𝒟_open := (hZ_star p hp).2.2 θ hθ
      have hd_τ := hinner_s hpθ 0 (fun ν => hvar_s (θ * p.1, p.2) hpθ i ν)
      have hsym_θ := hvac.lorentzian.symm (patchPos4 Z (θ * p.1, p.2)) (hZ_adm _ hpθ)
      have hsym_dot :
          dotProduct (patchFrame4 Z (θ * p.1, p.2) 0)
            ((g4 (patchPos4 Z (θ * p.1, p.2))).mulVec (patchCovDerivVar4 g4 Z (θ * p.1, p.2) i)) =
          dotProduct (patchCovDerivVar4 g4 Z (θ * p.1, p.2) i)
            ((g4 (patchPos4 Z (θ * p.1, p.2))).mulVec (patchFrame4 Z (θ * p.1, p.2) 0)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
        have h1 : g4 (patchPos4 Z (θ * p.1, p.2)) μ ν = g4 (patchPos4 Z (θ * p.1, p.2)) ν μ :=
          congrFun (congrFun hsym_θ.eq ν) μ
        rw [h1]; ring
      have hd0 : HasDerivAt
          (fun τ => dotProduct (patchFrame4 Z (τ, p.2) 0)
            ((g4 (patchPos4 Z (τ, p.2))).mulVec (patchVarVec4 Z (τ, p.2) i))) 0 (θ * p.1) := by
        change HasDerivAt _ (dotProduct (patchFrame4 Z (θ * p.1, p.2) 0)
          ((g4 (patchPos4 Z (θ * p.1, p.2))).mulVec (patchCovDerivVar4 g4 Z (θ * p.1, p.2) i)))
          (θ * p.1) at hd_τ
        rwa [hsym_dot, hcov_orth_U (θ * p.1, p.2) hpθ i] at hd_τ
      have hlin : HasDerivAt (fun t : ℝ => t * p.1) (1 * p.1) θ :=
        (hasDerivAt_id θ).mul_const p.1
      exact (show HasDerivAt
          ((fun τ => dotProduct (patchFrame4 Z (τ, p.2) 0)
            ((g4 (patchPos4 Z (τ, p.2))).mulVec (patchVarVec4 Z (τ, p.2) i))) ∘
            fun t : ℝ => t * p.1) 0 θ from
        (hd0.comp θ hlin).congr_deriv (by ring))
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
      fun θ hθ => (hφ_deriv θ hθ).continuousAt.continuousWithinAt
    have hφ_eq : φ 1 = φ 0 := by
      have hle1 : φ 0 ≤ φ 1 :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hφ_cont
          (fun θ hθ => (hφ_deriv θ (interior_subset hθ)).hasDerivWithinAt)
          (fun _ _ => le_rfl) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hle2 : -φ 0 ≤ -φ 1 :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hφ_cont.neg
          (fun θ hθ => by simpa using (hφ_deriv θ (interior_subset hθ)).neg.hasDerivWithinAt)
          (fun _ _ => le_rfl) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      linarith
    have hφ0_zero : φ 0 = 0 := by
      have hy_adm : p.2 ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W} :=
        (hZ_star p hp).1
      obtain ⟨hp0, hfr0, hvar0, _, _⟩ := hinit0 p.2 hy_adm
      let p₀ := mkSpacetimePt4 (-a) p.2
      have hsym0 := hvac.lorentzian.symm p₀ hy_adm
      have hh0 : (admSpatialBlock4 g4 p₀).PosDef := hy_adm.2
      have hn0 := (hpt_adm p₀ hy_adm).1
      have hcovec0 := (admObserverCovec4_eq_and_unit g4 p₀ hsym0 hh0 hn0).1
      dsimp [φ]
      rw [zero_mul, hp0, hfr0 0, initLorentzFrame4_zero, hvar0 i]
      have hsym_dot : dotProduct (admObserverVec4 g4 p₀)
            ((g4 p₀).mulVec (fun μ => basisE4 (spatialIdx4 i) μ)) =
          dotProduct (fun μ => basisE4 (spatialIdx4 i) μ) (admObserverCovec4 g4 p₀) := by
        unfold admObserverCovec4
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
        have h1 : g4 p₀ μ ν = g4 p₀ ν μ := congrFun (congrFun hsym0.eq ν) μ
        rw [h1]; ring
      rw [hsym_dot]
      simp only [dotProduct]
      rw [Finset.sum_eq_single (spatialIdx4 i)]
      · simp [hcovec0 (spatialIdx4 i), spatialIdx4_ne_zero i]
      · intro μ _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hφ1 : φ 1 = dotProduct (patchFrame4 Z p 0)
        ((g4 (patchPos4 Z p)).mulVec (patchVarVec4 Z p i)) := by
      dsimp [φ]; rw [one_mul]
    have hsym_p := hvac.lorentzian.symm (patchPos4 Z p) (hZ_adm p hp)
    have hsym_dot : dotProduct (patchVarVec4 Z p i)
          ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) =
        dotProduct (patchFrame4 Z p 0)
          ((g4 (patchPos4 Z p)).mulVec (patchVarVec4 Z p i)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      have h1 : g4 (patchPos4 Z p) μ ν = g4 (patchPos4 Z p) ν μ :=
        congrFun (congrFun hsym_p.eq ν) μ
      rw [h1]; ring
    rw [hsym_dot, ← hφ1, hφ_eq, hφ0_zero]
  -- 4. Orthonormal spatial frame expansion of `V_i` and `h' = Jᵀ * J`.
  have hvar_decomp : ∀ p ∈ 𝒟_open, ∀ i : Fin 3, ∀ μ : Fin 4,
      patchVarVec4 Z p i μ =
        ∑ B : Fin 3, patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) μ := by
    intro p hp i μ
    have hq_adm := hZ_adm p hp
    have hsym_p := hvac.lorentzian.symm (patchPos4 Z p) hq_adm
    obtain ⟨_, _, _, _, hdecomp, _, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian hq_adm (hZ_orth p hp)
    have hv0 : dotProduct (patchVarVec4 Z p i)
        ((g4 (state20Pos (Z p))).mulVec (state20Frame (Z p) 0)) = 0 := hvar_orth_U p hp i
    rw [hdecomp (patchVarVec4 Z p i) μ, hv0, neg_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun B _ => ?_
    congr 1
    dsimp [patchJacobiJ3, patchFrame4, patchPos4]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
    have h1 : g4 (state20Pos (Z p)) ν α = g4 (state20Pos (Z p)) α ν :=
      congrFun (congrFun hsym_p.eq α) ν
    rw [h1]; ring
  have hsync_eq : ∀ p ∈ 𝒟_open,
      patchSyncMetric3 g4 Z p = (patchJacobiJ3 g4 Z p)ᵀ * patchJacobiJ3 g4 Z p := by
    intro p hp
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [patchSyncMetric3, Matrix.of_apply]
    have hvi : patchVarVec4 Z p i =
        fun μ => ∑ A : Fin 3, patchJacobiJ3 g4 Z p A i * patchFrame4 Z p (spatialIdx4 A) μ := by
      ext μ; exact hvar_decomp p hp i μ
    have hvj : patchVarVec4 Z p j =
        fun ν => ∑ B : Fin 3, patchJacobiJ3 g4 Z p B j * patchFrame4 Z p (spatialIdx4 B) ν := by
      ext ν; exact hvar_decomp p hp j ν
    rw [hvi, hvj]
    have hbilin :
        dotProduct (fun μ => ∑ A : Fin 3, patchJacobiJ3 g4 Z p A i * patchFrame4 Z p (spatialIdx4 A) μ)
          ((g4 (patchPos4 Z p)).mulVec
            (fun ν => ∑ B : Fin 3, patchJacobiJ3 g4 Z p B j * patchFrame4 Z p (spatialIdx4 B) ν)) =
        ∑ A : Fin 3, ∑ B : Fin 3,
          patchJacobiJ3 g4 Z p A i * patchJacobiJ3 g4 Z p B j *
            dotProduct (patchFrame4 Z p (spatialIdx4 A))
              ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p (spatialIdx4 B))) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_four]
      ring
    rw [hbilin]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single A]
    · have horthA := hZ_orth p hp (spatialIdx4 A) (spatialIdx4 A)
      have h1 : dotProduct (patchFrame4 Z p (spatialIdx4 A))
          ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p (spatialIdx4 A))) = 1 := by
        simpa [patchFrame4, patchPos4, minkowskiMetric4, spatialIdx4] using horthA
      rw [h1, mul_one, Matrix.transpose_apply]
    · intro B _ hne
      have horthAB := hZ_orth p hp (spatialIdx4 A) (spatialIdx4 B)
      have hne4 : spatialIdx4 A ≠ spatialIdx4 B := fun h => hne (spatialIdx4_injective h).symm
      have h0 : dotProduct (patchFrame4 Z p (spatialIdx4 A))
          ((g4 (patchPos4 Z p)).mulVec (patchFrame4 Z p (spatialIdx4 B))) = 0 := by
        simpa [patchFrame4, patchPos4, minkowskiMetric4, hne4] using horthAB
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ A)).elim
  -- 5. `∂_s J_{A i} = K_{A i}` and `∂_s K_{A i} = (R_mat * J)_{A i}`.
  have hJ_s : ∀ p ∈ 𝒟_open, ∀ A i : Fin 3,
      HasDerivAt (fun τ => patchJacobiJ3 g4 Z (τ, p.2) A i) (patchJacobiK3 g4 Z p A i) p.1 := by
    intro p hp A i
    exact hinner_s hp (spatialIdx4 A) (fun ν => hvar_s p hp i ν)
  have hK_s : ∀ p ∈ 𝒟_open, ∀ A i : Fin 3,
      HasDerivAt (fun τ => patchJacobiK3 g4 Z (τ, p.2) A i)
        ((patchTidalR3 g4 Z p * patchJacobiJ3 g4 Z p) A i) p.1 := by
    intro p hp A i
    let q := patchPos4 Z p
    have hq_adm : q ∈ windowAdmOpen4 W := hZ_adm p hp
    have hΓ_sym : ∀ ρ α β : Fin 4, christoffel4 g4 q ρ α β = christoffel4 g4 q ρ β α :=
      fun ρ α β => christoffel4_symm hU_adm hvac.lorentzian hq_adm ρ α β
    have hcov_s : ∀ ρ : Fin 4,
        HasDerivAt (fun τ => patchCovDerivVar4 g4 Z (τ, p.2) i ρ)
          ((∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
              riemann4 g4 q ρ β α σ *
                patchFrame4 Z p 0 α * patchFrame4 Z p 0 β * patchVarVec4 Z p i σ) -
           (∑ α : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 q ρ α μ *
                patchFrame4 Z p 0 α * patchCovDerivVar4 g4 Z p i μ)) p.1 := by
      intro ρ
      have hUρ_cd : ContDiffOn ℝ 2 (fun r => patchFrame4 Z r 0 ρ) 𝒟_open :=
        (hfr_cd 0 ρ).of_le (by simp)
      have hmix := mixed_deriv_s_y3 h𝒟_open hUρ_cd (v := basisVec3 i)
        (show (p.1, p.2) ∈ 𝒟_open by simpa using hp)
      have hev_Uz : (fun z : Vec3 => deriv (fun τ => patchFrame4 Z (τ, z) 0 ρ) p.1) =ᶠ[nhds p.2]
          (fun z : Vec3 => - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 Z (p.1, z)) ρ α β *
              patchFrame4 Z (p.1, z) 0 α * patchFrame4 Z (p.1, z) 0 β) := by
        have hmem : (fun z : Vec3 => (p.1, z)) ⁻¹' 𝒟_open ∈ nhds p.2 :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (h𝒟_open.mem_nhds (by simpa using hp))
        filter_upwards [hmem] with z hz
        exact (hfr_s (p.1, z) hz 0 ρ).deriv
      have hpos_z_fd : HasFDerivAt (fun z : Vec3 => patchPos4 Z (p.1, z))
          ((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 := by
        have hd : DifferentiableAt ℝ (patchPos4 Z) (p.1, p.2) :=
          (hpos_cd.contDiffAt (h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
        exact (show HasFDerivAt ((patchPos4 Z) ∘ Prod.mk p.1) _ p.2 from
          HasFDerivAt.comp p.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2))
      have hpos_z_vi : ((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
          (basisVec3 i) = ∑ σ : Fin 4, patchVarVec4 Z p i σ • basisE4 σ := by
        apply PiLp.ext
        intro σ
        rw [piLp_sum_apply, Finset.sum_eq_single σ]
        · simp only [PiLp.smul_apply, basisE4_apply_eq, ↓reduceIte, smul_eq_mul, mul_one]
          have h1 := (contDiffOn_spatial_fderiv3_top h𝒟_open
            ((coordCLM4 σ).contDiff.comp_contDiffOn hpos_cd) (basisVec3 i)).1 p hp
          have hd : DifferentiableAt ℝ (patchPos4 Z) p :=
            (hpos_cd.contDiffAt (h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
          have h2 := DFunLike.congr_fun
            (((coordCLM4 σ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv) (0, basisVec3 i)
          dsimp only [patchVarVec4]
          exact (h1.trans h2).symm
        · intro τ _ hne; simp [PiLp.smul_apply, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ σ)).elim
      have hΓ_z_fd : ∀ α β : Fin 4,
          (fderiv ℝ (fun z : Vec3 => christoffel4 g4 (patchPos4 Z (p.1, z)) ρ α β) p.2)
            (basisVec3 i) =
            ∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
              patchVarVec4 Z p i σ := by
        intro α β
        have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
          ((hΓ_adm ρ α β).of_le (by simp)) hq_adm
        have hcomp := (hdiff.hasFDerivAt.comp p.2 hpos_z_fd).fderiv
        have h1 := DFunLike.congr_fun hcomp (basisVec3 i)
        change (fderiv ℝ (fun z : Vec3 => christoffel4 g4 (patchPos4 Z (p.1, z)) ρ α β) p.2)
            (basisVec3 i) =
          (fderiv ℝ (fun r => christoffel4 g4 r ρ α β) q)
            (((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) (basisVec3 i)) at h1
        rw [h1, hpos_z_vi, map_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      have hU_z_fd : ∀ μ : Fin 4,
          HasFDerivAt (fun z : Vec3 => patchFrame4 Z (p.1, z) 0 μ)
            ((fderiv ℝ (fun r => patchFrame4 Z r 0 μ) (p.1, p.2)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 := by
        intro μ
        have hd : DifferentiableAt ℝ (fun r => patchFrame4 Z r 0 μ) (p.1, p.2) :=
          ((hfr_cd 0 μ).contDiffAt (h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
        exact (show HasFDerivAt ((fun r => patchFrame4 Z r 0 μ) ∘ Prod.mk p.1) _ p.2 from
          HasFDerivAt.comp p.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2))
      have hU_line : ∀ μ : Fin 4,
          HasDerivAt (fun t : ℝ => patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 μ)
            (fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 μ) p.2 (basisVec3 i)) 0 := by
        intro μ
        rw [(hU_z_fd μ).fderiv]
        exact hasDerivAt_line_of_hasFDerivAt (hU_z_fd μ)
      have hΓ_z_hasFD : ∀ α β : Fin 4,
          HasFDerivAt (fun z : Vec3 => christoffel4 g4 (patchPos4 Z (p.1, z)) ρ α β)
            ((fderiv ℝ (fun r => christoffel4 g4 r ρ α β) q).comp
              ((fderiv ℝ (patchPos4 Z) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))) p.2 := by
        intro α β
        have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
          ((hΓ_adm ρ α β).of_le (by simp)) hq_adm
        exact (show HasFDerivAt ((fun r => christoffel4 g4 r ρ α β) ∘
            fun z => patchPos4 Z (p.1, z)) _ p.2 from
          HasFDerivAt.comp p.2 hdiff.hasFDerivAt hpos_z_fd)
      have hΓ_line : ∀ α β : Fin 4,
          HasDerivAt (fun t : ℝ =>
              christoffel4 g4 (patchPos4 Z (p.1, p.2 + t • basisVec3 i)) ρ α β)
            (∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
              patchVarVec4 Z p i σ) 0 := by
        intro α β
        have hval := DFunLike.congr_fun (hΓ_z_hasFD α β).fderiv (basisVec3 i)
        rw [← hΓ_z_fd α β, hval]
        exact hasDerivAt_line_of_hasFDerivAt (hΓ_z_hasFD α β)
      have hspray_line : HasDerivAt
          (fun t : ℝ => - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 Z (p.1, p.2 + t • basisVec3 i)) ρ α β *
              patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 α *
              patchFrame4 Z (p.1, p.2 + t • basisVec3 i) 0 β)
          (- ∑ α : Fin 4, ∑ β : Fin 4,
            ((((∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
                  patchVarVec4 Z p i σ) * patchFrame4 Z p 0 α +
                christoffel4 g4 q ρ α β *
                  fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 α) p.2 (basisVec3 i)) *
                patchFrame4 Z p 0 β) +
              (christoffel4 g4 q ρ α β * patchFrame4 Z p 0 α) *
                fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 β) p.2 (basisVec3 i))) 0 := by
        refine HasDerivAt.neg (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_)
        have h1 := ((hΓ_line α β).mul (hU_line α)).mul (hU_line β)
        simp only [Pi.mul_def, zero_smul, add_zero] at h1
        exact h1
      have hmix_val : fderiv ℝ (fun z => deriv (fun τ => patchFrame4 Z (τ, z) 0 ρ) p.1) p.2
          (basisVec3 i) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            ((((∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
                  patchVarVec4 Z p i σ) * patchFrame4 Z p 0 α +
                christoffel4 g4 q ρ α β *
                  fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 α) p.2 (basisVec3 i)) *
                patchFrame4 Z p 0 β) +
              (christoffel4 g4 q ρ α β * patchFrame4 Z p 0 α) *
                fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 β) p.2 (basisVec3 i)) := by
        have hspray_diff : DifferentiableAt ℝ
            (fun z : Vec3 => - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g4 (patchPos4 Z (p.1, z)) ρ α β *
                patchFrame4 Z (p.1, z) 0 α * patchFrame4 Z (p.1, z) 0 β) p.2 :=
          DifferentiableAt.neg (DifferentiableAt.fun_sum fun α _ =>
            DifferentiableAt.fun_sum fun β _ =>
              (((hΓ_z_hasFD α β).differentiableAt.mul
                (hU_z_fd α).differentiableAt).mul (hU_z_fd β).differentiableAt))
        rw [hev_Uz.fderiv_eq]
        exact (hasDerivAt_line_of_hasFDerivAt hspray_diff.hasFDerivAt).unique hspray_line
      rw [hmix_val] at hmix
      have hΓ_s : ∀ α σ : Fin 4,
          HasDerivAt (fun τ => christoffel4 g4 (patchPos4 Z (τ, p.2)) ρ α σ)
            (∑ β : Fin 4, pderivE4 β (fun r => christoffel4 g4 r ρ α σ) q *
              patchFrame4 Z p 0 β) p.1 := by
        intro α σ
        have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
          ((hΓ_adm ρ α σ).of_le (by simp)) hq_adm
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt p.1 (hpos_s p hp)
        have hval : (fderiv ℝ (fun r => christoffel4 g4 r ρ α σ) q)
              (∑ β : Fin 4, patchFrame4 Z p 0 β • basisE4 β) =
            ∑ β : Fin 4, pderivE4 β (fun r => christoffel4 g4 r ρ α σ) q *
              patchFrame4 Z p 0 β := by
          rw [map_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rwa [hval] at hcomp
      have hconn_s : HasDerivAt
          (fun τ => ∑ α : Fin 4, ∑ σ : Fin 4,
            christoffel4 g4 (patchPos4 Z (τ, p.2)) ρ α σ *
              patchFrame4 Z (τ, p.2) 0 α * patchVarVec4 Z (τ, p.2) i σ)
          (∑ α : Fin 4, ∑ σ : Fin 4,
            ((((∑ β : Fin 4, pderivE4 β (fun r => christoffel4 g4 r ρ α σ) q *
                  patchFrame4 Z p 0 β) * patchFrame4 Z p 0 α +
                christoffel4 g4 q ρ α σ *
                  (- ∑ β : Fin 4, ∑ γ : Fin 4,
                      christoffel4 g4 q α β γ * patchFrame4 Z p 0 β * patchFrame4 Z p 0 γ)) *
                patchVarVec4 Z p i σ) +
              (christoffel4 g4 q ρ α σ * patchFrame4 Z p 0 α) *
                fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 σ) p.2 (basisVec3 i))) p.1 := by
        refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun σ _ => ?_
        exact ((hΓ_s α σ).mul (hfr_s p hp 0 α)).mul (hvar_s p hp i σ)
      have hsum_raw := hmix.add hconn_s
      change HasDerivAt (fun τ => patchCovDerivVar4 g4 Z (τ, p.2) i ρ) _ p.1 at hsum_raw
      refine hsum_raw.congr_deriv ?_
      -- Fast `Finset.sum_comm` Riemann curvature identity (zero 4-fold `Fin.sum_univ_four`).
      let dU : Fin 4 → ℝ := fun μ => fderiv ℝ (fun z => patchFrame4 Z (p.1, z) 0 μ) p.2 (basisVec3 i)
      let U0 : Fin 4 → ℝ := patchFrame4 Z p 0
      let Vi : Fin 4 → ℝ := patchVarVec4 Z p i
      let Gam : Fin 4 → Fin 4 → Fin 4 → ℝ := fun τ α β => christoffel4 g4 q τ α β
      have hGam_sym : ∀ τ α β : Fin 4, Gam τ α β = Gam τ β α := hΓ_sym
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
      dsimp [riemann4, patchCovDerivVar4]
      change (- ∑ α : Fin 4, ∑ β : Fin 4,
          ((((∑ σ : Fin 4, dGam σ α β * Vi σ) * U0 α + Gam ρ α β * dU α) * U0 β) +
            (Gam ρ α β * U0 α) * dU β)) +
        (∑ α : Fin 4, ∑ σ : Fin 4,
          ((((∑ β : Fin 4, dGam β α σ * U0 β) * U0 α +
              Gam ρ α σ * (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam α β γ * U0 β * U0 γ)) * Vi σ) +
            (Gam ρ α σ * U0 α) * dU σ)) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
          ((dGam α σ β - dGam σ α β) +
            ∑ μ : Fin 4, (Gam ρ α μ * Gam μ σ β - Gam ρ σ μ * Gam μ α β)) *
            U0 α * U0 β * Vi σ) -
        (∑ α : Fin 4, ∑ μ : Fin 4,
          Gam ρ α μ * U0 α *
            (dU μ + ∑ γ : Fin 4, ∑ σ : Fin 4, Gam μ γ σ * U0 γ * Vi σ))
      have hlhs_split :
          (- ∑ α : Fin 4, ∑ β : Fin 4,
            ((((∑ σ : Fin 4, dGam σ α β * Vi σ) * U0 α + Gam ρ α β * dU α) * U0 β) +
              (Gam ρ α β * U0 α) * dU β)) +
          (∑ α : Fin 4, ∑ σ : Fin 4,
            ((((∑ β : Fin 4, dGam β α σ * U0 β) * U0 α +
                Gam ρ α σ * (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam α β γ * U0 β * U0 γ)) * Vi σ) +
              (Gam ρ α σ * U0 α) * dU σ)) =
          (- ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam σ α β * U0 α * U0 β * Vi σ) -
          (∑ α : Fin 4, ∑ β : Fin 4, Gam ρ α β * dU α * U0 β) -
          (∑ α : Fin 4, ∑ β : Fin 4, Gam ρ α β * U0 α * dU β) +
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ) -
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ) +
          (∑ α : Fin 4, ∑ σ : Fin 4, Gam ρ α σ * U0 α * dU σ) := by
        have h1 : ∀ α β : Fin 4,
            ((((∑ σ : Fin 4, dGam σ α β * Vi σ) * U0 α + Gam ρ α β * dU α) * U0 β) +
              (Gam ρ α β * U0 α) * dU β) =
            ((∑ σ : Fin 4, dGam σ α β * U0 α * U0 β * Vi σ) + Gam ρ α β * dU α * U0 β) +
              Gam ρ α β * U0 α * dU β := by
          intro α β
          simp only [add_mul, Finset.sum_mul]
          refine congrArg₂ (· + ·)
            (congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ _ => by ring) (by ring))
            (by ring)
        have h2 : ∀ α σ : Fin 4,
            ((((∑ β : Fin 4, dGam β α σ * U0 β) * U0 α +
                Gam ρ α σ * (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam α β γ * U0 β * U0 γ)) * Vi σ) +
              (Gam ρ α σ * U0 α) * dU σ) =
            ((∑ β : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ) -
              ∑ β : Fin 4, ∑ γ : Fin 4, Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ) +
              Gam ρ α σ * U0 α * dU σ := by
          intro α σ
          simp only [add_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
          have ha : (∑ β : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ) +
              (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam ρ α σ * (Gam α β γ * U0 β * U0 γ) * Vi σ) =
              (∑ β : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ) -
              ∑ β : Fin 4, ∑ γ : Fin 4, Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ := by
            rw [sub_eq_add_neg]
            refine congrArg (_ + ·) (congrArg Neg.neg ?_)
            exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
          rw [ha]
        simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      have hrhs_split :
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            ((dGam α σ β - dGam σ α β) +
              ∑ μ : Fin 4, (Gam ρ α μ * Gam μ σ β - Gam ρ σ μ * Gam μ α β)) *
              U0 α * U0 β * Vi σ) -
          (∑ α : Fin 4, ∑ μ : Fin 4,
            Gam ρ α μ * U0 α *
              (dU μ + ∑ γ : Fin 4, ∑ σ : Fin 4, Gam μ γ σ * U0 γ * Vi σ)) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam α σ β * U0 α * U0 β * Vi σ) -
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam σ α β * U0 α * U0 β * Vi σ) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ α μ * Gam μ σ β * U0 α * U0 β * Vi σ) -
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ σ μ * Gam μ α β * U0 α * U0 β * Vi σ) -
          (∑ α : Fin 4, ∑ μ : Fin 4, Gam ρ α μ * U0 α * dU μ) -
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
            Gam ρ α μ * Gam μ γ σ * U0 α * U0 γ * Vi σ) := by
        have h1 : ∀ α β σ : Fin 4,
            ((dGam α σ β - dGam σ α β) +
              ∑ μ : Fin 4, (Gam ρ α μ * Gam μ σ β - Gam ρ σ μ * Gam μ α β)) *
              U0 α * U0 β * Vi σ =
            ((dGam α σ β * U0 α * U0 β * Vi σ - dGam σ α β * U0 α * U0 β * Vi σ) +
              ∑ μ : Fin 4, Gam ρ α μ * Gam μ σ β * U0 α * U0 β * Vi σ) -
              ∑ μ : Fin 4, Gam ρ σ μ * Gam μ α β * U0 α * U0 β * Vi σ := by
          intro α β σ
          simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
          ring
        have h2 : ∀ α μ : Fin 4,
            Gam ρ α μ * U0 α *
              (dU μ + ∑ γ : Fin 4, ∑ σ : Fin 4, Gam μ γ σ * U0 γ * Vi σ) =
            Gam ρ α μ * U0 α * dU μ +
              ∑ γ : Fin 4, ∑ σ : Fin 4, Gam ρ α μ * Gam μ γ σ * U0 α * U0 γ * Vi σ := by
          intro α μ
          simp only [mul_add, Finset.mul_sum]
          refine congrArg (Gam ρ α μ * U0 α * dU μ + ·)
            (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun σ _ => by ring)
        simp_rw [h1, h2]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      have hdU_swap :
          (∑ α : Fin 4, ∑ β : Fin 4, Gam ρ α β * dU α * U0 β) =
          (∑ α : Fin 4, ∑ β : Fin 4, Gam ρ α β * U0 α * dU β) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hGam_sym ρ α β]; ring
      have hdGam_swap :
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam α σ β * U0 α * U0 β * Vi σ) := by
        calc (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ)
            = ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam β α σ * U0 β * U0 α * Vi σ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, dGam β σ α * U0 β * U0 α * Vi σ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun σ _ => ?_
              rw [hdGam_sym β α σ]
      have hGG_swap1 :
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ σ μ * Gam μ α β * U0 α * U0 β * Vi σ) := by
        calc (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
                Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ)
            = ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
                Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ := Finset.sum_comm
          _ = ∑ σ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
                Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ σ : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4,
                Gam ρ α σ * Gam α β γ * U0 β * U0 γ * Vi σ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
                Gam ρ σ α * Gam α β γ * U0 β * U0 γ * Vi σ := by
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun σ _ =>
                Finset.sum_congr rfl fun α _ => ?_
              rw [hGam_sym ρ α σ]
      have hGG_swap2 :
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
            Gam ρ α μ * Gam μ γ σ * U0 α * U0 γ * Vi σ) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ α μ * Gam μ σ β * U0 α * U0 β * Vi σ) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        calc (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
                Gam ρ α μ * Gam μ γ σ * U0 α * U0 γ * Vi σ)
            = ∑ γ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
                Gam ρ α μ * Gam μ γ σ * U0 α * U0 γ * Vi σ := Finset.sum_comm
          _ = ∑ γ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
                Gam ρ α μ * Gam μ σ γ * U0 α * U0 γ * Vi σ := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ => ?_
              rw [hGam_sym μ γ σ]
      rw [hlhs_split, hrhs_split, hdU_swap, hdGam_swap, hGG_swap1, hGG_swap2]; ring
    have hd_K := hinner_s hp (spatialIdx4 A) hcov_s
    refine hd_K.congr_deriv ?_
    have hcancel_conn : ∀ ν : Fin 4,
        ((∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            riemann4 g4 q ν β α σ *
              patchFrame4 Z p 0 α * patchFrame4 Z p 0 β * patchVarVec4 Z p i σ) -
         (∑ α : Fin 4, ∑ μ : Fin 4,
            christoffel4 g4 q ν α μ *
              patchFrame4 Z p 0 α * patchCovDerivVar4 g4 Z p i μ)) +
        (∑ α : Fin 4, ∑ σ : Fin 4,
          christoffel4 g4 q ν α σ *
            patchFrame4 Z p 0 α * patchCovDerivVar4 g4 Z p i σ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
          riemann4 g4 q ν β α σ *
            patchFrame4 Z p 0 α * patchFrame4 Z p 0 β * patchVarVec4 Z p i σ := by
      intro ν; ring
    change dotProduct (patchFrame4 Z p (spatialIdx4 A))
      ((g4 q).mulVec (fun ν =>
        ((∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            riemann4 g4 q ν β α σ *
              patchFrame4 Z p 0 α * patchFrame4 Z p 0 β * patchVarVec4 Z p i σ) -
         (∑ α : Fin 4, ∑ μ : Fin 4,
            christoffel4 g4 q ν α μ *
              patchFrame4 Z p 0 α * patchCovDerivVar4 g4 Z p i μ)) +
        (∑ α : Fin 4, ∑ σ : Fin 4,
          christoffel4 g4 q ν α σ *
            patchFrame4 Z p 0 α * patchCovDerivVar4 g4 Z p i σ))) =
      (patchTidalR3 g4 Z p * patchJacobiJ3 g4 Z p) A i
    simp_rw [hcancel_conn, hvar_decomp p hp i]
    rw [Matrix.mul_apply]
    dsimp [patchTidalR3, riemannCov4, dotProduct, Matrix.mulVec, q]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    -- Reorder `(τ, ν, α, β, σ, B)` to `(B, τ, β, α, σ, ν)`.
    calc (∑ τ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ B : Fin 3,
            patchFrame4 Z p (spatialIdx4 A) τ *
              (g4 (patchPos4 Z p) τ ν *
                (riemann4 g4 (patchPos4 Z p) ν β α σ *
                  patchFrame4 Z p 0 α * patchFrame4 Z p 0 β *
                  (patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) σ))))
        = ∑ τ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ B : Fin 3, ∑ σ : Fin 4,
            patchFrame4 Z p (spatialIdx4 A) τ *
              (g4 (patchPos4 Z p) τ ν *
                (riemann4 g4 (patchPos4 Z p) ν β α σ *
                  patchFrame4 Z p 0 α * patchFrame4 Z p 0 β *
                  (patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) σ))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ τ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ B : Fin 3, ∑ β : Fin 4, ∑ σ : Fin 4,
            patchFrame4 Z p (spatialIdx4 A) τ *
              (g4 (patchPos4 Z p) τ ν *
                (riemann4 g4 (patchPos4 Z p) ν β α σ *
                  patchFrame4 Z p 0 α * patchFrame4 Z p 0 β *
                  (patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) σ))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ τ : Fin 4, ∑ ν : Fin 4, ∑ B : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            patchFrame4 Z p (spatialIdx4 A) τ *
              (g4 (patchPos4 Z p) τ ν *
                (riemann4 g4 (patchPos4 Z p) ν β α σ *
                  patchFrame4 Z p 0 α * patchFrame4 Z p 0 β *
                  (patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) σ))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ τ : Fin 4, ∑ B : Fin 3, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            patchFrame4 Z p (spatialIdx4 A) τ *
              (g4 (patchPos4 Z p) τ ν *
                (riemann4 g4 (patchPos4 Z p) ν β α σ *
                  patchFrame4 Z p 0 α * patchFrame4 Z p 0 β *
                  (patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) σ))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ B : Fin 3, ∑ τ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            patchFrame4 Z p (spatialIdx4 A) τ *
              (g4 (patchPos4 Z p) τ ν *
                (riemann4 g4 (patchPos4 Z p) ν β α σ *
                  patchFrame4 Z p 0 α * patchFrame4 Z p 0 β *
                  (patchJacobiJ3 g4 Z p B i * patchFrame4 Z p (spatialIdx4 B) σ))) := Finset.sum_comm
      _ = ∑ B : Fin 3, ∑ τ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
            g4 (patchPos4 Z p) τ ν * riemann4 g4 (patchPos4 Z p) ν β α σ *
              patchFrame4 Z p (spatialIdx4 A) τ * patchFrame4 Z p 0 β *
              patchFrame4 Z p 0 α * patchFrame4 Z p (spatialIdx4 B) σ *
              patchJacobiJ3 g4 Z p B i := by
          refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun τ _ => ?_
          refine (Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          refine (Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
  exact ⟨hvar_s, hcov_orth_U, hvar_orth_U, hvar_decomp, hsync_eq, hJ_s, hK_s⟩

/-- **Frobenius Norm Bound on the `3 × 3` Tidal Curvature Matrix**:
At any `p ∈ 𝒟_open` with `q := patchPos4 Z p ∈ shrinkingCone4 R` and `0 < b_U`
(`b_U := -g4(U, T)`),
`Real.sqrt (frobNormSq3 (patchTidalR3 g4 Z p)) ≤ 16 * b_U ^ 4 * sliceCurvMax4 g4 0 (q 0)`. -/
lemma patchTidalR3_frob_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {Z : ℝ × Vec3 → State20} {p : ℝ × Vec3}
    (hq_cone : patchPos4 Z p ∈ shrinkingCone4 R)
    (horth : ∀ b c : Fin 4,
      dotProduct (patchFrame4 Z p b)
        (((dev.pullbackMetric Φ) (patchPos4 Z p)).mulVec (patchFrame4 Z p c)) =
        minkowskiMetric4 (patchPos4 Z p) b c)
    (hb_pos : 0 < - dotProduct (patchFrame4 Z p 0)
      (((dev.pullbackMetric Φ) (patchPos4 Z p)).mulVec
        (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 Z p)))) :
    let g4 := dev.pullbackMetric Φ
    let q := patchPos4 Z p
    let b_U := - dotProduct (patchFrame4 Z p 0) ((g4 q).mulVec (admObserverVec4 g4 q))
    Real.sqrt (frobNormSq3 (patchTidalR3 g4 Z p)) ≤ 16 * b_U ^ 4 * sliceCurvMax4 g4 0 (q 0) := by
  intro g4 q b_U
  obtain ⟨_, hcone_sub, hvac, _, _, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hq_adm : q ∈ windowAdmOpen4 W := hcone_sub hq_cone
  obtain ⟨_, _, _, _, _, _, htensor⟩ :=
    lorentzOrthonormalFrame_props hvac.lorentzian hq_adm horth
  let Em : Fin 4 → Fin 4 → ℝ := fun μ a => patchFrame4 Z p a μ
  let K_AB : Fin 3 × Fin 3 → (Fin 4 → Fin 4) := fun x =>
    Fin.cons (spatialIdx4 x.1)
      (Fin.cons 0 (Fin.cons 0 (Fin.cons (spatialIdx4 x.2) (Fin.elim0 : Fin 0 → Fin 4))))
  have hK_inj : Function.Injective K_AB := by
    intro x y hxy
    have h0 : K_AB x 0 = K_AB y 0 := congrFun hxy 0
    have h3 : K_AB x (Fin.succ (Fin.succ (Fin.succ 0))) =
        K_AB y (Fin.succ (Fin.succ (Fin.succ 0))) := congrFun hxy _
    have hx1 : x.1 = y.1 := spatialIdx4_injective (by simpa only [K_AB, Fin.cons_zero] using h0)
    have hx2 : x.2 = y.2 :=
      spatialIdx4_injective (by simpa only [K_AB, Fin.cons_succ, Fin.cons_zero] using h3)
    exact Prod.ext hx1 hx2
  have hentry_eq : ∀ A B : Fin 3,
      patchTidalR3 g4 Z p A B =
        genFrameTransform4 Em (iteratedCovRiemannGen4 g4 0 q) (K_AB (A, B)) := by
    intro A B
    dsimp only [patchTidalR3, Matrix.of_apply, K_AB, iteratedCovRiemannGen4, riemannGen4]
    rw [genFrameTransform4_cons]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [genFrameTransform4_cons]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [genFrameTransform4_cons]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [genFrameTransform4_cons]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ = Em τ (spatialIdx4 A) *
      (Em β 0 * (Em α 0 * (Em σ (spatialIdx4 B) * riemannCov4 g4 q τ β α σ)))
    dsimp only [Em]; ring
  have hfrob_le : frobNormSq3 (patchTidalR3 g4 Z p) ≤
      genObserverNormSq4 g4 q (patchFrame4 Z p 0) (iteratedCovRiemannGen4 g4 0 q) := by
    rw [htensor (iteratedCovRiemannGen4 g4 0 q)]
    dsimp [frobNormSq3]
    simp_rw [hentry_eq]
    rw [← Fintype.sum_prod_type (f := fun x : Fin 3 × Fin 3 =>
      (genFrameTransform4 Em (iteratedCovRiemannGen4 g4 0 q) (K_AB x)) ^ 2)]
    rw [← Finset.sum_image (f := fun K : Fin 4 → Fin 4 =>
      (genFrameTransform4 Em (iteratedCovRiemannGen4 g4 0 q) K) ^ 2)
      (fun x _ y _ hxy => hK_inj hxy)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hU_unit : dotProduct (patchFrame4 Z p 0) ((g4 q).mulVec (patchFrame4 Z p 0)) = -1 := by
    simpa [minkowskiMetric4] using horth 0 0
  have hT_unit := (hpt_adm q hq_adm).2.1
  have hcmp := (two_observer_genObserverNormSq4_le hvac.lorentzian hq_adm hU_unit hT_unit hb_pos
    (iteratedCovRiemannGen4 g4 0 q)).2
  have hmax := curvNorm4_le_sliceCurvMax4 dev W 0 ⟨hq_cone.1, hq_cone.2.1⟩
    (by simpa [Metric.mem_closedBall] using hq_cone.2.2)
  rw [mkSpacetimePt4_eta] at hmax
  calc Real.sqrt (frobNormSq3 (patchTidalR3 g4 Z p))
      ≤ genObserverNorm4 g4 q (patchFrame4 Z p 0) (iteratedCovRiemannGen4 g4 0 q) :=
        Real.sqrt_le_sqrt hfrob_le
    _ ≤ (2 * b_U) ^ 4 * curvNorm4 g4 0 q := hcmp
    _ = 16 * b_U ^ 4 * curvNorm4 g4 0 q := by ring
    _ ≤ 16 * b_U ^ 4 * sliceCurvMax4 g4 0 (q 0) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
/-- **Standalone `3 × 3` Jacobi-Lyapunov Matrix Integration Lemma**:
Given `3 × 3` matrix curves `J_fn, K_fn, R_fn` and scalar barrier `Ψ` on `[0, s₁]` (`s₁ < Λ * a`,
`Λ ≥ 2`) satisfying `J' = K`, `K' = R * J`, `frobNormSq3 (J 0) ≤ 3 * Λ`,
`Λ⁻¹ ‖w‖² ≤ wᵀ (J(0)ᵀ J(0)) w ≤ Λ ‖w‖²`, `√(frobNormSq3 (K 0)) ≤ 2 * Λ * H_a`,
`a * H_a ≤ (256 * Λ³)⁻¹`, `2000 * Λ³ * C_tidal * a ≤ 1`, and `√(frobNormSq3 (R τ)) ≤ C_tidal * Ψ'(τ)`
(`0 ≤ Ψ(τ) ≤ 2`, `Ψ(0) = 0`), the matrix `J_fn s₁` is nonsingular with uniform metric, Frobenius,
inverse-Frobenius, and velocity bounds. -/
lemma jacobi_lyapunov_matrix3_bounds
    {Λ a s₁ C_tidal H_a : ℝ}
    (hΛ : (2 : ℝ) ≤ Λ) (ha_pos : 0 < a) (hs₁ : 0 ≤ s₁) (hs₁_lt : s₁ < Λ * a)
    (hCtidal_pos : 0 < C_tidal)
    (haH_K : a * H_a ≤ (256 * Λ ^ 3)⁻¹)
    (ha_tidal_le : 2000 * Λ ^ 3 * C_tidal * a ≤ 1)
    {J_fn K_fn R_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Ψ dΨ_fn : ℝ → ℝ}
    (hJ0_frob : frobNormSq3 (J_fn 0) ≤ 3 * Λ)
    (hJ0_quad : ∀ w : Fin 3 → ℝ,
      Λ⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) ∧
      dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) ≤ Λ * (∑ i : Fin 3, (w i) ^ 2))
    (hK0_frob : Real.sqrt (frobNormSq3 (K_fn 0)) ≤ 2 * Λ * H_a)
    (hΨ_zero : Ψ 0 = 0)
    (hΨ_bounds : ∀ τ ∈ Icc 0 s₁, 0 ≤ Ψ τ ∧ Ψ τ ≤ 2)
    (hΨ_deriv : ∀ τ ∈ Icc 0 s₁,
      0 ≤ dΨ_fn τ ∧
      HasDerivWithinAt Ψ (dΨ_fn τ) (Icc 0 s₁) τ ∧
      Real.sqrt (frobNormSq3 (R_fn τ)) ≤ C_tidal * dΨ_fn τ)
    (hJ_d : ∀ τ ∈ Icc 0 s₁, ∀ A i : Fin 3,
      HasDerivAt (fun r => J_fn r A i) (K_fn τ A i) τ)
    (hK_d : ∀ τ ∈ Icc 0 s₁, ∀ A i : Fin 3,
      HasDerivAt (fun r => K_fn r A i) ((R_fn τ * J_fn τ) A i) τ) :
    (∀ w : Fin 3 → ℝ,
      (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
        dotProduct w (((J_fn s₁)ᵀ * J_fn s₁).mulVec w) ∧
      dotProduct w (((J_fn s₁)ᵀ * J_fn s₁).mulVec w) ≤
        4 * Λ * (∑ i : Fin 3, (w i) ^ 2)) ∧
    ((J_fn s₁)ᵀ * J_fn s₁).PosDef ∧
    IsUnit (J_fn s₁).det ∧
    frobNormSq3 (J_fn s₁) ≤ 81 * Λ ^ 2 ∧
    (∀ u : Fin 3 → ℝ,
      ∑ i : Fin 3, (((J_fn s₁)⁻¹.mulVec u) i) ^ 2 ≤ 4 * Λ * (∑ A : Fin 3, (u A) ^ 2)) ∧
    frobNormSq3 ((J_fn s₁)⁻¹) ≤ 12 * Λ ∧
    frobNormSq3 (K_fn s₁) ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ2 : (4 : ℝ) ≤ Λ ^ 2 := by nlinarith only [hΛ]
  let δ_K : ℝ := (256 * Λ ^ 2 * a)⁻¹
  have hδK_pos : 0 < δ_K := by dsimp only [δ_K]; positivity
  let fJ : ℝ → ℝ := fun τ => Real.sqrt (1 + frobNormSq3 (J_fn τ))
  let fK : ℝ → ℝ := fun τ => Real.sqrt (δ_K ^ 2 + frobNormSq3 (K_fn τ))
  let dJ_fn : ℝ → ℝ := fun τ =>
    (2 * ∑ A : Fin 3, ∑ i : Fin 3, J_fn τ A i * K_fn τ A i) / (2 * fJ τ)
  let dK_fn : ℝ → ℝ := fun τ =>
    (2 * ∑ A : Fin 3, ∑ i : Fin 3, K_fn τ A i * (R_fn τ * J_fn τ) A i) / (2 * fK τ)
  have hfJK_deriv : ∀ τ ∈ Icc 0 s₁,
      HasDerivWithinAt fJ (dJ_fn τ) (Icc 0 s₁) τ ∧
      HasDerivWithinAt fK (dK_fn τ) (Icc 0 s₁) τ ∧
      dJ_fn τ ≤ fK τ ∧
      dK_fn τ ≤ Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ := by
    intro τ hτ
    have hJ_sq_d : HasDerivAt (fun r => 1 + frobNormSq3 (J_fn r))
        (2 * ∑ A : Fin 3, ∑ i : Fin 3, J_fn τ A i * K_fn τ A i) τ := by
      have h1 : HasDerivAt (fun r => frobNormSq3 (J_fn r))
          (∑ A : Fin 3, ∑ i : Fin 3, 2 * J_fn τ A i * K_fn τ A i) τ := by
        dsimp only [frobNormSq3]
        refine HasDerivAt.fun_sum fun A _ => HasDerivAt.fun_sum fun i _ => ?_
        exact ((hJ_d τ hτ A i).pow 2).congr_deriv (by ring)
      refine (h1.const_add (1 : ℝ)).congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hK_sq_d : HasDerivAt (fun r => δ_K ^ 2 + frobNormSq3 (K_fn r))
        (2 * ∑ A : Fin 3, ∑ i : Fin 3, K_fn τ A i * (R_fn τ * J_fn τ) A i) τ := by
      have h1 : HasDerivAt (fun r => frobNormSq3 (K_fn r))
          (∑ A : Fin 3, ∑ i : Fin 3, 2 * K_fn τ A i * (R_fn τ * J_fn τ) A i) τ := by
        dsimp only [frobNormSq3]
        refine HasDerivAt.fun_sum fun A _ => HasDerivAt.fun_sum fun i _ => ?_
        exact ((hK_d τ hτ A i).pow 2).congr_deriv (by ring)
      refine (h1.const_add (δ_K ^ 2)).congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hfJ_pos : 0 < 1 + frobNormSq3 (J_fn τ) :=
      lt_of_lt_of_le zero_lt_one (by linarith [frobNormSq3_nonneg (J_fn τ)])
    have hfK_pos : 0 < δ_K ^ 2 + frobNormSq3 (K_fn τ) :=
      lt_of_lt_of_le (sq_pos_of_pos hδK_pos) (by linarith [frobNormSq3_nonneg (K_fn τ)])
    have hdJ : HasDerivAt fJ (dJ_fn τ) τ := hJ_sq_d.sqrt hfJ_pos.ne'
    have hdK : HasDerivAt fK (dK_fn τ) τ := hK_sq_d.sqrt hfK_pos.ne'
    refine ⟨hdJ.hasDerivWithinAt, hdK.hasDerivWithinAt, ?_, ?_⟩
    · have hnum : ∑ A : Fin 3, ∑ i : Fin 3, J_fn τ A i * K_fn τ A i ≤ fJ τ * fK τ := by
        calc ∑ A : Fin 3, ∑ i : Fin 3, J_fn τ A i * K_fn τ A i
            ≤ |∑ A : Fin 3, ∑ i : Fin 3, J_fn τ A i * K_fn τ A i| := le_abs_self _
          _ ≤ Real.sqrt (frobNormSq3 (J_fn τ)) * Real.sqrt (frobNormSq3 (K_fn τ)) :=
              abs_sum_mul_matrix3_le _ _
          _ ≤ fJ τ * fK τ :=
              mul_le_mul
                (Real.sqrt_le_sqrt (by linarith))
                (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ_K]))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hpos_fJ : 0 < 2 * fJ τ := mul_pos two_pos (Real.sqrt_pos.mpr hfJ_pos)
      dsimp only [dJ_fn]
      exact (div_le_iff₀ hpos_fJ).mpr (by linarith)
    · have hRJ : Real.sqrt (frobNormSq3 (R_fn τ * J_fn τ)) ≤
          Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ := by
        calc Real.sqrt (frobNormSq3 (R_fn τ * J_fn τ))
            ≤ Real.sqrt (frobNormSq3 (R_fn τ) * frobNormSq3 (J_fn τ)) :=
              Real.sqrt_le_sqrt (frobNormSq3_mul_le _ _)
          _ = Real.sqrt (frobNormSq3 (R_fn τ)) * Real.sqrt (frobNormSq3 (J_fn τ)) :=
              Real.sqrt_mul (frobNormSq3_nonneg _) _
          _ ≤ Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      have hnum : ∑ A : Fin 3, ∑ i : Fin 3, K_fn τ A i * (R_fn τ * J_fn τ) A i ≤
          fK τ * (Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ) := by
        calc ∑ A : Fin 3, ∑ i : Fin 3, K_fn τ A i * (R_fn τ * J_fn τ) A i
            ≤ |∑ A : Fin 3, ∑ i : Fin 3, K_fn τ A i * (R_fn τ * J_fn τ) A i| := le_abs_self _
          _ ≤ Real.sqrt (frobNormSq3 (K_fn τ)) * Real.sqrt (frobNormSq3 (R_fn τ * J_fn τ)) :=
              abs_sum_mul_matrix3_le _ _
          _ ≤ fK τ * (Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ) :=
              mul_le_mul (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ_K])) hRJ
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hpos_fK : 0 < 2 * fK τ := mul_pos two_pos (Real.sqrt_pos.mpr hfK_pos)
      dsimp only [dK_fn]
      exact (div_le_iff₀ hpos_fK).mpr (by linarith)
  have hfK0_mul : (Λ * a) * fK 0 ≤ (64 * Λ)⁻¹ := by
    have hfK0_sum : fK 0 ≤ δ_K + Real.sqrt (frobNormSq3 (K_fn 0)) := by
      have hsq' : δ_K ^ 2 + frobNormSq3 (K_fn 0) ≤
          (δ_K + Real.sqrt (frobNormSq3 (K_fn 0))) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (frobNormSq3_nonneg (K_fn 0))]
        have : 0 ≤ 2 * δ_K * Real.sqrt (frobNormSq3 (K_fn 0)) := by positivity
        linarith
      exact le_trans (Real.sqrt_le_sqrt hsq') (by rw [Real.sqrt_sq (by positivity)])
    have hterm1 : (Λ * a) * δ_K = (256 * Λ)⁻¹ := by
      dsimp only [δ_K]; field_simp [hΛ_pos.ne', ha_pos.ne']
    have hterm2 : (Λ * a) * (2 * Λ * H_a) ≤ (128 * Λ)⁻¹ := by
      have h1 : 2 * Λ ^ 2 * (a * H_a) ≤ 2 * Λ ^ 2 * (256 * Λ ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left haH_K (by positivity)
      have h2 : 2 * Λ ^ 2 * (256 * Λ ^ 3)⁻¹ = (128 * Λ)⁻¹ := by
        field_simp [hΛ_pos.ne']; ring
      have h3 : (Λ * a) * (2 * Λ * H_a) = 2 * Λ ^ 2 * (a * H_a) := by ring
      linarith
    have h34 : (256 * Λ)⁻¹ + (128 * Λ)⁻¹ ≤ (64 * Λ)⁻¹ := by
      have hpos64 : (0 : ℝ) < (64 * Λ)⁻¹ := by positivity
      have heq : (256 * Λ)⁻¹ + (128 * Λ)⁻¹ = (3 / 4 : ℝ) * (64 * Λ)⁻¹ := by
        field_simp [hΛ_pos.ne']; ring
      linarith
    calc (Λ * a) * fK 0
        ≤ (Λ * a) * (δ_K + 2 * Λ * H_a) :=
          mul_le_mul_of_nonneg_left (le_trans hfK0_sum (add_le_add le_rfl hK0_frob))
            (by positivity)
      _ = (Λ * a) * δ_K + (Λ * a) * (2 * Λ * H_a) := by ring
      _ ≤ (64 * Λ)⁻¹ := le_trans (add_le_add (le_of_eq hterm1) hterm2) h34
  let W_JK : ℝ → ℝ := fun τ => fJ τ + (Λ * a - τ) * fK τ
  let E_lyap : ℝ → ℝ := fun τ => W_JK τ * Real.exp (- (Λ * a * C_tidal) * Ψ τ)
  have hW0_le : W_JK 0 ≤ 3 * Λ := by
    have hfJ0_le : fJ 0 ≤ 2 * Λ := by
      have hsq : 1 + frobNormSq3 (J_fn 0) ≤ (2 * Λ) ^ 2 := by nlinarith only [hΛ, hJ0_frob]
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
    have h64_le1 : (64 * Λ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hΛ])
    dsimp only [W_JK]; rw [sub_zero]; linarith
  have hfJ_le_6Λ : ∀ τ ∈ Icc 0 s₁, fJ τ ≤ 6 * Λ := by
    let dE_fn : ℝ → ℝ := fun τ =>
      (dJ_fn τ + ((-1) * fK τ + (Λ * a - τ) * dK_fn τ)) *
        Real.exp (- (Λ * a * C_tidal) * Ψ τ) +
      W_JK τ *
        (Real.exp (- (Λ * a * C_tidal) * Ψ τ) * ((- (Λ * a * C_tidal)) * dΨ_fn τ))
    have hE_d : ∀ τ ∈ Icc 0 s₁,
        HasDerivWithinAt E_lyap (dE_fn τ) (Icc 0 s₁) τ ∧ dE_fn τ ≤ 0 := by
      intro τ hτ
      obtain ⟨hdJ, hdK, hdJ_le, hdK_le⟩ := hfJK_deriv τ hτ
      obtain ⟨hdΨ_nn, hΨ_d, hR_le_Ψ⟩ := hΨ_deriv τ hτ
      have hlin_d : HasDerivWithinAt (fun r => Λ * a - r) (-1) (Icc 0 s₁) τ :=
        (((hasDerivAt_id τ).const_sub (Λ * a)).congr_deriv (by ring)).hasDerivWithinAt
      have hW_d : HasDerivWithinAt W_JK
          (dJ_fn τ + ((-1) * fK τ + (Λ * a - τ) * dK_fn τ)) (Icc 0 s₁) τ :=
        hdJ.add (hlin_d.mul hdK)
      have hexp_d : HasDerivWithinAt (fun r => Real.exp (- (Λ * a * C_tidal) * Ψ r))
          (Real.exp (- (Λ * a * C_tidal) * Ψ τ) * ((- (Λ * a * C_tidal)) * dΨ_fn τ))
          (Icc 0 s₁) τ :=
        (hΨ_d.const_mul (- (Λ * a * C_tidal))).exp
      refine ⟨hW_d.mul hexp_d, ?_⟩
      have hLa_sub_nn : 0 ≤ Λ * a - τ := by linarith [hτ.2, hs₁_lt]
      have hLa_sub_le : Λ * a - τ ≤ Λ * a := by linarith [hτ.1]
      have hfJ_nn : 0 ≤ fJ τ := Real.sqrt_nonneg _
      have hfK_nn : 0 ≤ fK τ := Real.sqrt_nonneg _
      have hfJ_le_W : fJ τ ≤ W_JK τ := by
        dsimp only [W_JK]; linarith [mul_nonneg hLa_sub_nn hfK_nn]
      have hW'_le : dJ_fn τ + ((-1) * fK τ + (Λ * a - τ) * dK_fn τ) ≤
          (Λ * a * C_tidal) * dΨ_fn τ * W_JK τ := by
        have h1 : dJ_fn τ + ((-1) * fK τ + (Λ * a - τ) * dK_fn τ) ≤
            (Λ * a - τ) * dK_fn τ := by linarith
        have h2 : (Λ * a - τ) * dK_fn τ ≤
            (Λ * a) * (Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ) :=
          le_trans (mul_le_mul_of_nonneg_left hdK_le hLa_sub_nn)
            (mul_le_mul_of_nonneg_right hLa_sub_le
              (mul_nonneg (Real.sqrt_nonneg _) hfJ_nn))
        have h3 : (Λ * a) * (Real.sqrt (frobNormSq3 (R_fn τ)) * fJ τ) ≤
            (Λ * a) * ((C_tidal * dΨ_fn τ) * W_JK τ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hR_le_Ψ hfJ_le_W hfJ_nn (mul_nonneg hCtidal_pos.le hdΨ_nn))
            (by positivity)
        linarith
      have hexp_pos : 0 < Real.exp (- (Λ * a * C_tidal) * Ψ τ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hW'_le hexp_pos.le
      dsimp only [dE_fn]
      linarith
    have hneg_mono : MonotoneOn (fun τ => - E_lyap τ) (Icc 0 s₁) := by
      have hcont : ContinuousOn (fun τ => - E_lyap τ) (Icc 0 s₁) :=
        fun τ hτ => (hE_d τ hτ).1.neg.continuousWithinAt
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₁) hcont
        (fun τ hτ => (hE_d τ (interior_subset hτ)).1.neg.mono interior_subset)
        (fun τ hτ => neg_nonneg.mpr (hE_d τ (interior_subset hτ)).2)
    intro τ hτ
    have hE_le : E_lyap τ ≤ E_lyap 0 := by
      have h1 := hneg_mono ⟨le_rfl, hs₁⟩ hτ hτ.1
      linarith
    have hE0 : E_lyap 0 = W_JK 0 := by
      dsimp only [E_lyap]; rw [hΨ_zero, mul_zero, Real.exp_zero, mul_one]
    rw [hE0] at hE_le
    have hW_le_exp : W_JK τ ≤ W_JK 0 * Real.exp ((Λ * a * C_tidal) * Ψ τ) := by
      have hm := mul_le_mul_of_nonneg_right hE_le (Real.exp_pos ((Λ * a * C_tidal) * Ψ τ)).le
      dsimp only [E_lyap] at hm
      rw [mul_assoc, ← Real.exp_add] at hm
      have hcancel : - (Λ * a * C_tidal) * Ψ τ + (Λ * a * C_tidal) * Ψ τ = 0 := by ring
      rw [hcancel, Real.exp_zero, mul_one] at hm
      exact hm
    have hexp_le2 : Real.exp ((Λ * a * C_tidal) * Ψ τ) ≤ 2 := by
      have hx_le : (Λ * a * C_tidal) * Ψ τ ≤ 1 / 2 := by
        have hΨ2 := (hΨ_bounds τ hτ).2
        have h1 : (Λ * a * C_tidal) * Ψ τ ≤ 2 * Λ * C_tidal * a := by
          have hm1 := mul_le_mul_of_nonneg_left hΨ2 (by positivity : (0 : ℝ) ≤ Λ * a * C_tidal)
          linarith
        have h2 : 2 * (2 * Λ * C_tidal * a) ≤ 2000 * Λ ^ 3 * C_tidal * a := by
          have hΛ3 : 4 * Λ ≤ 2000 * Λ ^ 3 := by nlinarith only [hΛ, hΛ2]
          have hm2 := mul_le_mul_of_nonneg_right hΛ3 (by positivity : (0 : ℝ) ≤ C_tidal * a)
          linarith
        linarith
      have h_one_sub : (1 : ℝ) / 2 ≤ Real.exp (- ((Λ * a * C_tidal) * Ψ τ)) :=
        le_trans (by linarith) (Real.add_one_le_exp (- ((Λ * a * C_tidal) * Ψ τ)))
      have hm := mul_le_mul_of_nonneg_right h_one_sub
        (by positivity : (0 : ℝ) ≤ 2 * Real.exp ((Λ * a * C_tidal) * Ψ τ))
      have hprod1 : Real.exp (- ((Λ * a * C_tidal) * Ψ τ)) *
          Real.exp ((Λ * a * C_tidal) * Ψ τ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hfJ_le_W : fJ τ ≤ W_JK τ := by
      dsimp only [W_JK]
      have h1 : 0 ≤ Λ * a - τ := by linarith [hτ.2, hs₁_lt]
      exact le_add_of_nonneg_right (mul_nonneg h1 (Real.sqrt_nonneg _))
    calc fJ τ ≤ W_JK τ := hfJ_le_W
      _ ≤ W_JK 0 * Real.exp ((Λ * a * C_tidal) * Ψ τ) := hW_le_exp
      _ ≤ (3 * Λ) * 2 := mul_le_mul hW0_le hexp_le2 (Real.exp_nonneg _) (by positivity)
      _ = 6 * Λ := by ring
  have hfK_le_all : ∀ τ ∈ Icc 0 s₁, fK τ ≤ (32 * Λ ^ 2 * a)⁻¹ := by
    let G_K : ℝ → ℝ := fun τ => (6 * Λ * C_tidal) * Ψ τ - fK τ
    let dG_fn : ℝ → ℝ := fun τ => (6 * Λ * C_tidal) * dΨ_fn τ - dK_fn τ
    have hG_d : ∀ τ ∈ Icc 0 s₁,
        HasDerivWithinAt G_K (dG_fn τ) (Icc 0 s₁) τ ∧ 0 ≤ dG_fn τ := by
      intro τ hτ
      obtain ⟨_, hdK, _, hdK_le⟩ := hfJK_deriv τ hτ
      obtain ⟨_, hΨ_d, hR_le_Ψ⟩ := hΨ_deriv τ hτ
      refine ⟨(hΨ_d.const_mul (6 * Λ * C_tidal)).sub hdK, ?_⟩
      have h1 : dK_fn τ ≤ Real.sqrt (frobNormSq3 (R_fn τ)) * (6 * Λ) :=
        le_trans hdK_le (mul_le_mul_of_nonneg_left (hfJ_le_6Λ τ hτ) (Real.sqrt_nonneg _))
      have h2 : Real.sqrt (frobNormSq3 (R_fn τ)) * (6 * Λ) ≤ (6 * Λ * C_tidal) * dΨ_fn τ := by
        have hm := mul_le_mul_of_nonneg_right hR_le_Ψ (by positivity : (0 : ℝ) ≤ 6 * Λ)
        linarith
      dsimp only [dG_fn]; linarith
    have hGK_mono : MonotoneOn G_K (Icc 0 s₁) := by
      have hcont : ContinuousOn G_K (Icc 0 s₁) :=
        fun τ hτ => (hG_d τ hτ).1.continuousWithinAt
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₁) hcont
        (fun τ hτ => (hG_d τ (interior_subset hτ)).1.mono interior_subset)
        (fun τ hτ => (hG_d τ (interior_subset hτ)).2)
    intro τ hτ
    have hle0 := hGK_mono ⟨le_rfl, hs₁⟩ hτ hτ.1
    dsimp only [G_K] at hle0
    rw [hΨ_zero, mul_zero, zero_sub] at hle0
    have hfK_le_sum : fK τ ≤ fK 0 + 12 * Λ * C_tidal := by
      have hΨ2 := (hΨ_bounds τ hτ).2
      have hm := mul_le_mul_of_nonneg_left hΨ2 (by positivity : (0 : ℝ) ≤ 6 * Λ * C_tidal)
      linarith
    have hmul_tidal : (Λ * a) * (12 * Λ * C_tidal) ≤ (64 * Λ)⁻¹ := by
      have hΛ3_nn : (0 : ℝ) ≤ Λ ^ 3 * C_tidal * a := by positivity
      have h1 : 768 * Λ ^ 3 * C_tidal * a ≤ 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (64 * Λ)⁻¹)
      have h3 : (64 * Λ)⁻¹ * (768 * Λ ^ 3 * C_tidal * a) = (Λ * a) * (12 * Λ * C_tidal) := by
        field_simp [hΛ_pos.ne']; ring
      rwa [h3, mul_one] at h2
    have hLa_fK : (Λ * a) * fK τ ≤ (32 * Λ)⁻¹ := by
      calc (Λ * a) * fK τ
          ≤ (Λ * a) * (fK 0 + 12 * Λ * C_tidal) :=
            mul_le_mul_of_nonneg_left hfK_le_sum (by positivity)
        _ = (Λ * a) * fK 0 + (Λ * a) * (12 * Λ * C_tidal) := by ring
        _ ≤ (64 * Λ)⁻¹ + (64 * Λ)⁻¹ := add_le_add hfK0_mul hmul_tidal
        _ = (32 * Λ)⁻¹ := by field_simp [hΛ_pos.ne']; ring
    have hdiv := mul_le_mul_of_nonneg_left hLa_fK (by positivity : (0 : ℝ) ≤ (Λ * a)⁻¹)
    have h1 : (Λ * a)⁻¹ * ((Λ * a) * fK τ) = fK τ := by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have h2 : (Λ * a)⁻¹ * (32 * Λ)⁻¹ = (32 * Λ ^ 2 * a)⁻¹ := by
      field_simp [hΛ_pos.ne', ha_pos.ne']
    rwa [h1, h2] at hdiv
  have hsync_bounds : ∀ w : Fin 3 → ℝ,
      (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
        dotProduct w (((J_fn s₁)ᵀ * J_fn s₁).mulVec w) ∧
      dotProduct w (((J_fn s₁)ᵀ * J_fn s₁).mulVec w) ≤
        4 * Λ * (∑ i : Fin 3, (w i) ^ 2) := by
    intro w
    let nw : ℝ := Real.sqrt (∑ i : Fin 3, (w i) ^ 2)
    have hnw_sq : nw ^ 2 = ∑ i : Fin 3, (w i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnw_nn : 0 ≤ nw := Real.sqrt_nonneg _
    let v_fn : ℝ → Fin 3 → ℝ := fun τ A => ∑ i : Fin 3, J_fn τ A i * w i
    have hv_diff : ∀ A : Fin 3, |v_fn s₁ A - v_fn 0 A| ≤ (32 * Λ)⁻¹ * nw := by
      intro A
      let C_sl : ℝ := (32 * Λ ^ 2 * a)⁻¹ * nw
      have hC_nn : 0 ≤ C_sl := by dsimp only [C_sl]; positivity
      have hv_d : ∀ τ ∈ Icc 0 s₁,
          HasDerivWithinAt (fun r => v_fn r A) (∑ i : Fin 3, K_fn τ A i * w i) (Icc 0 s₁) τ ∧
          |∑ i : Fin 3, K_fn τ A i * w i| ≤ C_sl := by
        intro τ hτ
        have hd : HasDerivAt (fun r => v_fn r A) (∑ i : Fin 3, K_fn τ A i * w i) τ :=
          HasDerivAt.fun_sum fun i _ => (hJ_d τ hτ A i).mul_const (w i)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => K_fn τ A i) w
        have hrow_le : ∑ i : Fin 3, (K_fn τ A i) ^ 2 ≤ (fK τ) ^ 2 := by
          rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ_K) (frobNormSq3_nonneg (K_fn τ)))]
          have h1 : ∑ i : Fin 3, (K_fn τ A i) ^ 2 ≤ frobNormSq3 (K_fn τ) :=
            Finset.single_le_sum (fun B _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_univ A)
          linarith [sq_nonneg δ_K]
        have habs_sq : (∑ i : Fin 3, K_fn τ A i * w i) ^ 2 ≤ (fK τ * nw) ^ 2 := by
          rw [mul_pow, hnw_sq]
          exact le_trans hcs (mul_le_mul_of_nonneg_right hrow_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have habs_le : |∑ i : Fin 3, K_fn τ A i * w i| ≤ C_sl := by
          have h1 : |∑ i : Fin 3, K_fn τ A i * w i| ≤ fK τ * nw :=
            abs_le.mpr (abs_le_of_sq_le_sq' habs_sq (mul_nonneg (Real.sqrt_nonneg _) hnw_nn))
          exact le_trans h1 (mul_le_mul_of_nonneg_right (hfK_le_all τ hτ) hnw_nn)
        exact ⟨hd.hasDerivWithinAt, habs_le⟩
      have hup : v_fn s₁ A - v_fn 0 A ≤ s₁ * C_sl := by
        let g_up : ℝ → ℝ := fun τ => C_sl * τ - v_fn τ A
        have hcont : ContinuousOn g_up (Icc 0 s₁) := fun τ hτ =>
          (((hasDerivAt_id τ).const_mul C_sl).hasDerivWithinAt.sub
            (hv_d τ hτ).1).continuousWithinAt
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₁) hcont
          (fun τ hτ =>
            ((((hasDerivAt_id τ).const_mul C_sl).congr_deriv (mul_one C_sl)).hasDerivWithinAt.sub
              ((hv_d τ (interior_subset hτ)).1)).mono interior_subset)
          (fun τ hτ => by
            have hb := (abs_le.mp (hv_d τ (interior_subset hτ)).2).2
            linarith)
          ⟨le_rfl, hs₁⟩ ⟨hs₁, le_rfl⟩ hs₁
        dsimp only [g_up] at hmono
        linarith
      have hlow : -(s₁ * C_sl) ≤ v_fn s₁ A - v_fn 0 A := by
        let g_low : ℝ → ℝ := fun τ => C_sl * τ + v_fn τ A
        have hcont : ContinuousOn g_low (Icc 0 s₁) := fun τ hτ =>
          (((hasDerivAt_id τ).const_mul C_sl).hasDerivWithinAt.add
            (hv_d τ hτ).1).continuousWithinAt
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₁) hcont
          (fun τ hτ =>
            ((((hasDerivAt_id τ).const_mul C_sl).congr_deriv (mul_one C_sl)).hasDerivWithinAt.add
              ((hv_d τ (interior_subset hτ)).1)).mono interior_subset)
          (fun τ hτ => by
            have hb := (abs_le.mp (hv_d τ (interior_subset hτ)).2).1
            linarith)
          ⟨le_rfl, hs₁⟩ ⟨hs₁, le_rfl⟩ hs₁
        dsimp only [g_low] at hmono
        linarith
      have hsC : s₁ * C_sl ≤ (32 * Λ)⁻¹ * nw := by
        calc s₁ * C_sl ≤ (Λ * a) * ((32 * Λ ^ 2 * a)⁻¹ * nw) :=
              mul_le_mul_of_nonneg_right hs₁_lt.le hC_nn
          _ = (32 * Λ)⁻¹ * nw := by field_simp [hΛ_pos.ne', ha_pos.ne']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let v0_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (v_fn 0)
    let vs_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (v_fn s₁)
    have hv0_norm_sq : ‖v0_euc‖ ^ 2 = dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      change ∑ A : Fin 3, (v_fn 0 A) ^ 2 = dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w)
      simp only [v_fn, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, sq]
      ring
    have hvs_norm_sq : ‖vs_euc‖ ^ 2 = dotProduct w (((J_fn s₁)ᵀ * J_fn s₁).mulVec w) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      change ∑ A : Fin 3, (v_fn s₁ A) ^ 2 = dotProduct w (((J_fn s₁)ᵀ * J_fn s₁).mulVec w)
      simp only [v_fn, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, sq]
      ring
    have hv0_bds := hJ0_quad w
    rw [← hnw_sq, ← hv0_norm_sq] at hv0_bds
    have hv0_low : (Real.sqrt Λ)⁻¹ * nw ≤ ‖v0_euc‖ := by
      have h1 : ((Real.sqrt Λ)⁻¹ * nw) ^ 2 ≤ ‖v0_euc‖ ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hΛ_pos.le]; exact hv0_bds.1
      exact le_of_sq_le_sq h1 (norm_nonneg _)
    have hv0_high : ‖v0_euc‖ ≤ Real.sqrt Λ * nw := by
      have h1 : ‖v0_euc‖ ^ 2 ≤ (Real.sqrt Λ * nw) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΛ_pos.le]; exact hv0_bds.2
      exact le_of_sq_le_sq h1 (by positivity)
    have hdiff_norm : ‖vs_euc - v0_euc‖ ≤ (16 * Λ)⁻¹ * nw := by
      have hsq : ‖vs_euc - v0_euc‖ ^ 2 ≤ ((16 * Λ)⁻¹ * nw) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ A : Fin 3, ‖(vs_euc - v0_euc) A‖ ^ 2 ≤ ((32 * Λ)⁻¹ * nw) ^ 2 := by
          intro A
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          change |v_fn s₁ A - v_fn 0 A| ^ 2 ≤ ((32 * Λ)⁻¹ * nw) ^ 2
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg (mul_nonneg (by positivity) hnw_nn)]
            exact hv_diff A)
        calc ∑ A : Fin 3, ‖(vs_euc - v0_euc) A‖ ^ 2
            ≤ ∑ _A : Fin 3, ((32 * Λ)⁻¹ * nw) ^ 2 := Finset.sum_le_sum fun A _ => hterm A
          _ = 3 * ((32 * Λ)⁻¹ * nw) ^ 2 := by simp
          _ ≤ 4 * ((32 * Λ)⁻¹ * nw) ^ 2 := by linarith [sq_nonneg ((32 * Λ)⁻¹ * nw)]
          _ = ((16 * Λ)⁻¹ * nw) ^ 2 := by field_simp [hΛ_pos.ne']; ring
      exact le_of_sq_le_sq hsq (by positivity)
    have h16_le_half_sqrt : (16 * Λ)⁻¹ ≤ (1 / 2 : ℝ) * (Real.sqrt Λ)⁻¹ := by
      have hsqrt_le : Real.sqrt Λ ≤ Λ := by
        have h1 : (Real.sqrt Λ) ^ 2 ≤ Λ ^ 2 := by
          rw [Real.sq_sqrt hΛ_pos.le]; nlinarith only [hΛ]
        exact le_of_sq_le_sq h1 hΛ_pos.le
      have h2_le_16 : 2 * Real.sqrt Λ ≤ 16 * Λ := by linarith
      have hinv := inv_anti₀ (by positivity : 0 < 2 * Real.sqrt Λ) h2_le_16
      have heq : (2 * Real.sqrt Λ)⁻¹ = (1 / 2 : ℝ) * (Real.sqrt Λ)⁻¹ := by
        field_simp [(Real.sqrt_pos.mpr hΛ_pos).ne']
      rwa [heq] at hinv
    have hdiff_half : ‖vs_euc - v0_euc‖ ≤ (1 / 2 : ℝ) * (Real.sqrt Λ)⁻¹ * nw :=
      le_trans hdiff_norm (mul_le_mul_of_nonneg_right h16_le_half_sqrt hnw_nn)
    have hvs_low : (1 / 2 : ℝ) * (Real.sqrt Λ)⁻¹ * nw ≤ ‖vs_euc‖ := by
      have htri : ‖v0_euc‖ ≤ ‖vs_euc‖ + ‖vs_euc - v0_euc‖ := by
        have h := norm_add_le vs_euc (v0_euc - vs_euc)
        rw [add_sub_cancel, norm_sub_rev] at h
        exact h
      linarith
    have hvs_high : ‖vs_euc‖ ≤ 2 * Real.sqrt Λ * nw := by
      have htri : ‖vs_euc‖ ≤ ‖v0_euc‖ + ‖vs_euc - v0_euc‖ := by
        have h := norm_add_le v0_euc (vs_euc - v0_euc)
        rwa [add_sub_cancel] at h
      have h_inv_le_sqrt : (1 / 2 : ℝ) * (Real.sqrt Λ)⁻¹ ≤ Real.sqrt Λ := by
        have h1 : (1 : ℝ) ≤ Real.sqrt Λ := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hΛ])
        have h2 : (Real.sqrt Λ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      have hm := mul_le_mul_of_nonneg_right h_inv_le_sqrt hnw_nn
      linarith
    rw [← hvs_norm_sq, ← hnw_sq]
    constructor
    · have h1 := pow_le_pow_left₀ (by positivity) hvs_low 2
      have h2 : ((1 / 2 : ℝ) * (Real.sqrt Λ)⁻¹ * nw) ^ 2 = (4 * Λ)⁻¹ * nw ^ 2 := by
        rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hΛ_pos.le]
        field_simp [hΛ_pos.ne']; ring
      rwa [h2] at h1
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) hvs_high 2
      have h2 : (2 * Real.sqrt Λ * nw) ^ 2 = 4 * Λ * nw ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hΛ_pos.le]; ring
      rwa [h2] at h1
  have hsync_posDef : ((J_fn s₁)ᵀ * J_fn s₁).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hsym_mat : ((J_fn s₁)ᵀ * J_fn s₁).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    refine ⟨hsym_mat, fun w hw => ?_⟩
    have hsum_pos : 0 < ∑ i : Fin 3, (w i) ^ 2 := by
      by_contra hnot
      have h0 : ∑ i : Fin 3, (w i) ^ 2 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply hw; ext i
      have hi0 : (w i) ^ 2 = 0 :=
        le_antisymm (by
          rw [← h0]
          exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hi0
    have hlow := (hsync_bounds w).1
    have hpos : 0 < (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) := by positivity
    rw [star_trivial]
    exact lt_of_lt_of_le hpos hlow
  have hJ_unit : IsUnit (J_fn s₁).det := by
    have hdet_pos := hsync_posDef.det_pos
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet_pos
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos
  have hJ_frob_s₁ : frobNormSq3 (J_fn s₁) ≤ 81 * Λ ^ 2 := by
    have h1 : (Real.sqrt (1 + frobNormSq3 (J_fn s₁))) ^ 2 ≤ (6 * Λ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfJ_le_6Λ s₁ ⟨hs₁, le_rfl⟩) 2
    have hnn := frobNormSq3_nonneg (J_fn s₁)
    rw [Real.sq_sqrt (by linarith only [hnn])] at h1
    nlinarith only [h1, hΛ]
  have hJinv_vec : ∀ u : Fin 3 → ℝ,
      ∑ i : Fin 3, (((J_fn s₁)⁻¹.mulVec u) i) ^ 2 ≤ 4 * Λ * (∑ A : Fin 3, (u A) ^ 2) := by
    intro u
    let Js := J_fn s₁
    let w := Js⁻¹.mulVec u
    have hJw : Js.mulVec w = u := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Js hJ_unit, Matrix.one_mulVec]
    have hquad_u : dotProduct w ((Jsᵀ * Js).mulVec w) = ∑ A : Fin 3, (u A) ^ 2 := by
      have h1 : dotProduct w ((Jsᵀ * Js).mulVec w) =
          dotProduct (Js.mulVec w) (Js.mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three]
        ring
      rw [h1, hJw]
      simp [dotProduct, sq]
    have hlow := (hsync_bounds w).1
    rw [hquad_u] at hlow
    have hm := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 * Λ)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hm
  have hJinv_frob : frobNormSq3 ((J_fn s₁)⁻¹) ≤ 12 * Λ := by
    let Js := J_fn s₁
    dsimp only [frobNormSq3]
    rw [Finset.sum_comm]
    have hcol : ∀ A : Fin 3, ∑ i : Fin 3, (Js⁻¹ i A) ^ 2 ≤ 4 * Λ := by
      intro A
      have hv := hJinv_vec (stdBasisFun3 A)
      have heq_l : (∑ i : Fin 3, ((Js⁻¹.mulVec (stdBasisFun3 A)) i) ^ 2) =
          ∑ i : Fin 3, (Js⁻¹ i A) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [Matrix.mulVec, dotProduct, stdBasisFun3]
        rw [Finset.sum_eq_single A]
        · simp
        · intro B _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ A)).elim
      have heq_r : (∑ B : Fin 3, (stdBasisFun3 A B) ^ 2) = 1 := by
        rw [Finset.sum_eq_single A]
        · simp [stdBasisFun3]
        · intro B _ hne; simp [stdBasisFun3, hne]
        · intro h; exact (h (Finset.mem_univ A)).elim
      rw [heq_l, heq_r, mul_one] at hv
      exact hv
    calc ∑ A : Fin 3, ∑ i : Fin 3, (Js⁻¹ i A) ^ 2
        ≤ ∑ _A : Fin 3, 4 * Λ := Finset.sum_le_sum fun A _ => hcol A
      _ = 12 * Λ := by simp; ring
  have hK_frob_s₁ : frobNormSq3 (K_fn s₁) ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 := by
    have h1 : (Real.sqrt (δ_K ^ 2 + frobNormSq3 (K_fn s₁))) ^ 2 ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfK_le_all s₁ ⟨hs₁, le_rfl⟩) 2
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ_K) (frobNormSq3_nonneg (K_fn s₁)))] at h1
    have hδ_nn := sq_nonneg δ_K
    linarith only [h1, hδ_nn]
  exact ⟨hsync_bounds, hsync_posDef, hJ_unit, hJ_frob_s₁, hJinv_vec, hJinv_frob, hK_frob_s₁⟩

/-- Pure 5-fold finite-sum reordering identity for `G_U`-norm of `∇U` in an orthonormal frame. -/
lemma quad_trace_frame_reord4 (F G C : Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (∑ a : Fin 4, F α a * F β a) * G μ ν * C α μ * C β ν) =
    ∑ a : Fin 4,
      dotProduct (fun μ => ∑ α : Fin 4, F α a * C α μ)
        ((Matrix.of G).mulVec (fun ν => ∑ β : Fin 4, F β a * C β ν)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  calc (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 4,
          F α a * F β a * G μ ν * C α μ * C β ν)
      = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ a : Fin 4, ∑ ν : Fin 4,
          F α a * F β a * G μ ν * C α μ * C β ν :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          F α a * F β a * G μ ν * C α μ * C β ν :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ α : Fin 4, ∑ a : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          F α a * F β a * G μ ν * C α μ * C β ν :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          F α a * F β a * G μ ν * C α μ * C β ν := Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
          F α a * C α μ * (G μ ν * (F β a * C β ν)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring

/-- **Standalone Pointwise `(DE)⁻¹` Equivalence and `|∇U_loc|_{G_U} ≤ (8 * Λ * a)⁻¹` Lemma**:
At any point `(s₁, y) ∈ 𝒟_open` where `patchPos4 Z (s₁, y) ∈ shrinkingCone4 R` and the Jacobi
matrix `J = patchJacobiJ3 g4 Z (s₁, y)` is invertible with `|(J⁻¹ u)|² ≤ 4 * Λ * |u|²`,
`frobNormSq3 (J⁻¹) ≤ 12 * Λ`, and `frobNormSq3 K ≤ ((32 * Λ² * a)⁻¹)²`, `patchPos4 Z` has
invertible strict Fréchet derivative `DE_equiv` with explicit inverse norm bound
`‖DE_equiv.symm X‖ ≤ 7 * Λ² * b_U * ‖X‖`, and any local observer vector field `U_loc` agreeing
with `patchFrame4 Z · 0` near `(s₁, y)` satisfies `unitObserverDeformationNorm4 g4 U_loc q ≤ (8 * Λ * a)⁻¹`. -/
lemma patch_DE_equiv_and_deformation_bound
    {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ a : ℝ} (hΛ : (2 : ℝ) ≤ Λ) (ha_pos : 0 < a)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {𝒟_open : Set (ℝ × Vec3)} {Z : ℝ × Vec3 → State20}
    (h𝒟_open : IsOpen 𝒟_open)
    (hpos_cd : ContDiffOn ℝ (⊤ : ℕ∞) (patchPos4 Z) 𝒟_open)
    (hfr_cd : ∀ b μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchFrame4 Z p b μ) 𝒟_open)
    (hZ_ode : ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 (dev.pullbackMetric Φ) (Z p)) p.1)
    (hZ_orth : ∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
      dotProduct (state20Frame (Z p) b)
        (((dev.pullbackMetric Φ) (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
        minkowskiMetric4 (state20Pos (Z p)) b c)
    (hcov_orth_U : ∀ p ∈ 𝒟_open, ∀ i : Fin 3,
      dotProduct (patchCovDerivVar4 (dev.pullbackMetric Φ) Z p i)
        (((dev.pullbackMetric Φ) (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) = 0)
    (hvar_orth_U : ∀ p ∈ 𝒟_open, ∀ i : Fin 3,
      dotProduct (patchVarVec4 Z p i)
        (((dev.pullbackMetric Φ) (patchPos4 Z p)).mulVec (patchFrame4 Z p 0)) = 0)
    (hvar_decomp : ∀ p ∈ 𝒟_open, ∀ i : Fin 3, ∀ μ : Fin 4,
      patchVarVec4 Z p i μ =
        ∑ B : Fin 3, patchJacobiJ3 (dev.pullbackMetric Φ) Z p B i *
          patchFrame4 Z p (spatialIdx4 B) μ)
    {s₁ : ℝ} {y : Vec3}
    (hp_s₁ : (s₁, y) ∈ 𝒟_open)
    (hq_s₁_cone : patchPos4 Z (s₁, y) ∈ shrinkingCone4 R)
    (hb1_s₁ : 1 ≤ - dotProduct (patchFrame4 Z (s₁, y) 0)
      (((dev.pullbackMetric Φ) (patchPos4 Z (s₁, y))).mulVec
        (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 Z (s₁, y)))))
    (hJ_unit : IsUnit (patchJacobiJ3 (dev.pullbackMetric Φ) Z (s₁, y)).det)
    (hJinv_vec : ∀ u : Fin 3 → ℝ,
      ∑ i : Fin 3, (((patchJacobiJ3 (dev.pullbackMetric Φ) Z (s₁, y))⁻¹.mulVec u) i) ^ 2 ≤
        4 * Λ * (∑ A : Fin 3, (u A) ^ 2))
    (hJinv_frob : frobNormSq3 ((patchJacobiJ3 (dev.pullbackMetric Φ) Z (s₁, y))⁻¹) ≤ 12 * Λ)
    (hK_frob_s₁ : frobNormSq3 (patchJacobiK3 (dev.pullbackMetric Φ) Z (s₁, y)) ≤
      ((32 * Λ ^ 2 * a)⁻¹) ^ 2) :
    let g4 := dev.pullbackMetric Φ
    let q := patchPos4 Z (s₁, y)
    let U := patchFrame4 Z (s₁, y) 0
    let b_U := - dotProduct U ((g4 q).mulVec (admObserverVec4 g4 q))
    (∃ DE_equiv : (ℝ × Vec3) ≃L[ℝ] SpacetimePt4,
      HasStrictFDerivAt (patchPos4 Z) (DE_equiv : (ℝ × Vec3) →L[ℝ] SpacetimePt4) (s₁, y) ∧
      (∀ X : SpacetimePt4,
        (DE_equiv.symm X).1 = - dotProduct (fun μ => X μ) ((g4 q).mulVec U) ∧
        ‖DE_equiv.symm X‖ ≤ 7 * Λ ^ 2 * b_U * ‖X‖)) ∧
    (∀ {U_loc : SpacetimePt4 → Fin 4 → ℝ},
      (∀ μ : Fin 4, DifferentiableAt ℝ (fun r => U_loc r μ) q) →
      ((fun p => U_loc (patchPos4 Z p)) =ᶠ[nhds (s₁, y)] (fun p => patchFrame4 Z p 0)) →
      unitObserverDeformationNorm4 g4 U_loc q ≤ (8 * Λ * a)⁻¹) := by
  intro g4 q U b_U
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨hU_adm, hcone_sub, hvac, _, _, _, _⟩ := windowAdmOpen4_props dev W
  have hstrict_E : HasStrictFDerivAt (patchPos4 Z) (fderiv ℝ (patchPos4 Z) (s₁, y)) (s₁, y) := by
    have hcd1 : ContDiffAt ℝ 1 (patchPos4 Z) (s₁, y) :=
      (hpos_cd.contDiffAt (h𝒟_open.mem_nhds hp_s₁)).of_le (by simp)
    exact hcd1.hasStrictFDerivAt (by norm_num)
  have hcurve_s : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : Vec3)) s₁ := by
    have hc := ((ContinuousLinearMap.inl ℝ ℝ Vec3).hasFDerivAt (x := s₁)).hasDerivAt
    have hconst : HasDerivAt (fun _ : ℝ => ((0 : ℝ), y)) ((0 : ℝ), (0 : Vec3)) s₁ :=
      hasDerivAt_const s₁ ((0 : ℝ), y)
    have hsum := hc.add hconst
    simp only [Pi.add_def, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at hsum
    exact hsum
  let L_DE : (ℝ × Vec3) →L[ℝ] SpacetimePt4 := fderiv ℝ (patchPos4 Z) (s₁, y)
  have hL_DE_apply : ∀ (σ : ℝ) (w : Vec3) (μ : Fin 4),
      (L_DE (σ, w)) μ = σ * U μ + ∑ i : Fin 3, w i * patchVarVec4 Z (s₁, y) i μ := by
    intro σ w μ
    have hsplit : (σ, w) = σ • ((1 : ℝ), (0 : Vec3)) + ∑ i : Fin 3, (w i) • ((0 : ℝ), basisVec3 i) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · apply PiLp.ext
        intro j
        rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum, piLp_sum_apply,
          Finset.sum_eq_single j]
        · simp [PiLp.smul_apply]
        · intro i _ hne; simp [PiLp.smul_apply, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hsplit, map_add, map_smul, map_sum]
    simp only [map_smul]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]
    have h10 : (L_DE (1, 0)) μ = U μ := by
      have hd : HasDerivAt (fun τ => patchPos4 Z (τ, y)) (L_DE (1, 0)) s₁ :=
        show HasDerivAt ((patchPos4 Z) ∘ fun τ : ℝ => (τ, y)) _ s₁ from
          hstrict_E.hasFDerivAt.comp_hasDerivAt s₁ hcurve_s
      have hd_μ := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt s₁ hd
      have hpos_s_μ : HasDerivAt (fun τ => (patchPos4 Z (τ, y)) μ) (U μ) s₁ := by
        have hd_z := ((coordCLM4 μ).comp state20Pos).hasFDerivAt.comp_hasDerivAt s₁
          (hZ_ode (s₁, y) hp_s₁)
        have hval : ((coordCLM4 μ).comp state20Pos) (geodesicFrameSpray20 g4 (Z (s₁, y))) = U μ := by
          change (state20Pos (geodesicFrameSpray20 g4 (Z (s₁, y)))) μ = U μ
          dsimp [geodesicFrameSpray20, U, patchFrame4]
          rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
          · simp [PiLp.smul_apply]
          · intro ν _ hne; simp [PiLp.smul_apply, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ μ)).elim
        rwa [hval] at hd_z
      exact hd_μ.unique hpos_s_μ
    rw [h10]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hvi := (contDiffOn_spatial_fderiv3_top h𝒟_open
      ((coordCLM4 μ).contDiff.comp_contDiffOn hpos_cd) (basisVec3 i)).1 (s₁, y) hp_s₁
    have h2 := DFunLike.congr_fun
      (((coordCLM4 μ).hasFDerivAt.comp (s₁, y) hstrict_E.hasFDerivAt).fderiv) (0, basisVec3 i)
    dsimp only [patchVarVec4]
    exact (hvi.trans h2).symm
  let Js := patchJacobiJ3 g4 Z (s₁, y)
  let c0_lin : SpacetimePt4 →ₗ[ℝ] ℝ :=
    { toFun := fun X => - dotProduct (fun μ => X μ) ((g4 q).mulVec U)
      map_add' := fun X Y => by
        simp only [PiLp.add_apply, dotProduct, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r X => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, dotProduct,
          mul_assoc, ← Finset.mul_sum]; ring }
  let w_lin : SpacetimePt4 →ₗ[ℝ] Vec3 :=
    { toFun := fun X => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Js⁻¹.mulVec fun A =>
          dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A)) ((g4 q).mulVec fun μ => X μ))
      map_add' := fun X Y => by
        apply PiLp.ext
        intro i
        change (∑ A : Fin 3, Js⁻¹ i A *
            ∑ μ : Fin 4, patchFrame4 Z (s₁, y) (spatialIdx4 A) μ *
              ∑ ν : Fin 4, g4 q μ ν * (X ν + Y ν)) =
          (∑ A : Fin 3, Js⁻¹ i A *
            ∑ μ : Fin 4, patchFrame4 Z (s₁, y) (spatialIdx4 A) μ *
              ∑ ν : Fin 4, g4 q μ ν * X ν) +
          (∑ A : Fin 3, Js⁻¹ i A *
            ∑ μ : Fin 4, patchFrame4 Z (s₁, y) (spatialIdx4 A) μ *
              ∑ ν : Fin 4, g4 q μ ν * Y ν)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r X => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct]
        change (∑ A : Fin 3, Js⁻¹ i A *
            ∑ μ : Fin 4, patchFrame4 Z (s₁, y) (spatialIdx4 A) μ *
              ∑ ν : Fin 4, g4 q μ ν * (r * X ν)) =
          r * ∑ A : Fin 3, Js⁻¹ i A *
            ∑ μ : Fin 4, patchFrame4 Z (s₁, y) (spatialIdx4 A) μ *
              ∑ ν : Fin 4, g4 q μ ν * X ν
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => by ring }
  let L_inv : SpacetimePt4 →L[ℝ] (ℝ × Vec3) :=
    (LinearMap.prod c0_lin w_lin).toContinuousLinearMap
  have hsym_q : ∀ μ ν : Fin 4, g4 q μ ν = g4 q ν μ := fun μ ν =>
    congrFun (congrFun (hvac.lorentzian.symm q (hcone_sub hq_s₁_cone)).eq ν) μ
  have hleft_inv : ∀ p_v : ℝ × Vec3, L_inv (L_DE p_v) = p_v := by
    rintro ⟨σ, w⟩
    have hL_vec : (fun μ => (L_DE (σ, w)) μ) =
        fun μ => σ * U μ + ∑ i : Fin 3, w i * patchVarVec4 Z (s₁, y) i μ := by
      ext μ; exact hL_DE_apply σ w μ
    have hc0 : c0_lin (L_DE (σ, w)) = σ := by
      dsimp [c0_lin]
      rw [hL_vec]
      have h1 : dotProduct (fun μ => σ * U μ + ∑ i : Fin 3, w i * patchVarVec4 Z (s₁, y) i μ)
            ((g4 q).mulVec U) =
          σ * dotProduct U ((g4 q).mulVec U) +
            ∑ i : Fin 3, w i * dotProduct (patchVarVec4 Z (s₁, y) i) ((g4 q).mulVec U) := by
        simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]; ring
      have hUU : dotProduct U ((g4 q).mulVec U) = -1 := by
        have h0 := hZ_orth (s₁, y) hp_s₁ 0 0
        dsimp only [U, q, patchFrame4, patchPos4]
        simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
      rw [h1, hUU]
      have hv_orth : ∀ i : Fin 3, dotProduct (patchVarVec4 Z (s₁, y) i) ((g4 q).mulVec U) = 0 :=
        fun i => hvar_orth_U (s₁, y) hp_s₁ i
      simp only [hv_orth, mul_zero, Finset.sum_const_zero]
      ring
    have hcw : (fun A => dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A))
          ((g4 q).mulVec fun μ => (L_DE (σ, w)) μ)) =
        Js.mulVec (fun i => w i) := by
      ext A
      rw [hL_vec]
      have h1 : dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A))
            ((g4 q).mulVec fun μ => σ * U μ + ∑ i : Fin 3, w i * patchVarVec4 Z (s₁, y) i μ) =
          σ * dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A)) ((g4 q).mulVec U) +
            ∑ i : Fin 3, w i * Js A i := by
        dsimp [Js, patchJacobiJ3, q]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three]; ring
      have heU : dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A)) ((g4 q).mulVec U) = 0 := by
        have h0 := hZ_orth (s₁, y) hp_s₁ (spatialIdx4 A) 0
        dsimp only [U, q, patchFrame4, patchPos4]
        simpa only [minkowskiMetric4, Matrix.diagonal_apply, spatialIdx4_ne_zero A, ↓reduceIte]
          using h0
      rw [h1, heU, mul_zero, zero_add]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    apply Prod.ext
    · exact hc0
    · ext i
      change ((Js⁻¹.mulVec fun A =>
        dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A))
          ((g4 q).mulVec fun μ => (L_DE (σ, w)) μ)) i) = w i
      rw [hcw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Js hJ_unit, Matrix.one_mulVec]
  have hright_inv : ∀ X : SpacetimePt4, L_DE (L_inv X) = X := by
    intro X
    obtain ⟨_, _, _, _, hdecomp_q, _, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian (hcone_sub hq_s₁_cone) (hZ_orth (s₁, y) hp_s₁)
    ext μ
    rw [hL_DE_apply (L_inv X).1 (L_inv X).2 μ]
    have h1 : (L_inv X).1 = - dotProduct (fun ν => X ν) ((g4 q).mulVec U) := rfl
    let cA : Fin 3 → ℝ := fun A =>
      dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A)) ((g4 q).mulVec fun ν => X ν)
    have h2 : (fun i => (L_inv X).2 i) = Js⁻¹.mulVec cA := rfl
    have hsum_var : (∑ i : Fin 3, (L_inv X).2 i * patchVarVec4 Z (s₁, y) i μ) =
        ∑ B : Fin 3, dotProduct (fun ν => X ν)
          ((g4 q).mulVec (patchFrame4 Z (s₁, y) (spatialIdx4 B))) *
          patchFrame4 Z (s₁, y) (spatialIdx4 B) μ := by
      simp only [hvar_decomp (s₁, y) hp_s₁ _ μ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hcoeff : (∑ i : Fin 3, (L_inv X).2 i * Js B i) = cA B := by
        have hJw : (Js.mulVec (fun i => (L_inv X).2 i)) B = cA B := by
          rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Js hJ_unit, Matrix.one_mulVec]
        rw [← hJw]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hmul_eq : (∑ i : Fin 3, (L_inv X).2 i * (Js B i * patchFrame4 Z (s₁, y) (spatialIdx4 B) μ)) =
          (∑ i : Fin 3, (L_inv X).2 i * Js B i) * patchFrame4 Z (s₁, y) (spatialIdx4 B) μ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul_eq, hcoeff]
      congr 1
      dsimp [cA]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
      rw [hsym_q α ν]; ring
    rw [h1, hsum_var]
    exact (hdecomp_q (fun ν => X ν) μ).symm
  let DE_equiv : (ℝ × Vec3) ≃L[ℝ] SpacetimePt4 :=
    ContinuousLinearEquiv.equivOfInverse L_DE L_inv hleft_inv hright_inv
  have hDE_symm_bound : ∀ X : SpacetimePt4,
      (DE_equiv.symm X).1 = - dotProduct (fun μ => X μ) ((g4 q).mulVec U) ∧
      ‖DE_equiv.symm X‖ ≤ 7 * Λ ^ 2 * b_U * ‖X‖ := by
    intro X
    have hsymm_eq : DE_equiv.symm X = L_inv X := rfl
    rw [hsymm_eq]
    refine ⟨rfl, ?_⟩
    obtain ⟨_, _, _, _, _, hGU_quad_q, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian (hcone_sub hq_s₁_cone) (hZ_orth (s₁, y) hp_s₁)
    obtain ⟨_, _, hGU_eucl_q, _⟩ :=
      orthonormal_frame_coord_bounds dev hΛ W hq_s₁_cone (hZ_orth (s₁, y) hp_s₁)
        (lt_of_lt_of_le zero_lt_one hb1_s₁)
    let cA : Fin 3 → ℝ := fun A =>
      dotProduct (patchFrame4 Z (s₁, y) (spatialIdx4 A)) ((g4 q).mulVec fun ν => X ν)
    have hc_sum_le : ((L_inv X).1) ^ 2 + ∑ A : Fin 3, (cA A) ^ 2 =
        dotProduct (fun μ => X μ) ((unitObserverMetric4 g4 q U).mulVec (fun μ => X μ)) := by
      have hq_quad := hGU_quad_q (fun μ => X μ)
      have hcA_sym : ∀ A : Fin 3,
          cA A = dotProduct (fun ν => X ν)
            ((g4 q).mulVec (patchFrame4 Z (s₁, y) (spatialIdx4 A))) := by
        intro A; dsimp [cA]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hsym_q α ν]; ring
      change (- dotProduct (fun μ => X μ) ((g4 q).mulVec U)) ^ 2 + ∑ A : Fin 3, (cA A) ^ 2 = _
      simp only [hcA_sym]
      exact hq_quad.symm
    have hc_sum_b : ((L_inv X).1) ^ 2 + ∑ A : Fin 3, (cA A) ^ 2 ≤
        12 * Λ ^ 3 * b_U ^ 2 * ‖X‖ ^ 2 := by
      have hX_norm_sq : (∑ μ : Fin 4, (X μ) ^ 2) = ‖X‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hc_sum_le, ← hX_norm_sq]
      exact (hGU_eucl_q (fun μ => X μ)).1
    have h1_le : |(L_inv X).1| ≤ 7 * Λ ^ 2 * b_U * ‖X‖ := by
      have hsq : ((L_inv X).1) ^ 2 ≤ (7 * Λ ^ 2 * b_U * ‖X‖) ^ 2 := by
        have hnn : 0 ≤ ∑ A : Fin 3, (cA A) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hΛ3_nn : (0 : ℝ) ≤ Λ ^ 3 := by positivity
        have h12_le : 12 * Λ ^ 3 ≤ 49 * Λ ^ 4 := by nlinarith only [hΛ, hΛ3_nn]
        calc ((L_inv X).1) ^ 2
            ≤ 12 * Λ ^ 3 * b_U ^ 2 * ‖X‖ ^ 2 := by linarith only [hc_sum_b, hnn]
          _ ≤ 49 * Λ ^ 4 * b_U ^ 2 * ‖X‖ ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right h12_le (by positivity : 0 ≤ b_U ^ 2 * ‖X‖ ^ 2)
              have hr1 : (12 * Λ ^ 3) * (b_U ^ 2 * ‖X‖ ^ 2) = 12 * Λ ^ 3 * b_U ^ 2 * ‖X‖ ^ 2 := by ring
              have hr2 : (49 * Λ ^ 4) * (b_U ^ 2 * ‖X‖ ^ 2) = 49 * Λ ^ 4 * b_U ^ 2 * ‖X‖ ^ 2 := by ring
              linarith only [hm, hr1, hr2]
          _ = (7 * Λ ^ 2 * b_U * ‖X‖) ^ 2 := by ring
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    have h2_le : ‖(L_inv X).2‖ ≤ 7 * Λ ^ 2 * b_U * ‖X‖ := by
      have hsq : ‖(L_inv X).2‖ ^ 2 ≤ (7 * Λ ^ 2 * b_U * ‖X‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have hw_le := hJinv_vec cA
        have hcA_le : ∑ A : Fin 3, (cA A) ^ 2 ≤ 12 * Λ ^ 3 * b_U ^ 2 * ‖X‖ ^ 2 := by
          have hnn1 := sq_nonneg ((L_inv X).1)
          linarith only [hc_sum_b, hnn1]
        calc ∑ i : Fin 3, (((L_inv X).2) i) ^ 2
            ≤ 4 * Λ * (∑ A : Fin 3, (cA A) ^ 2) := hw_le
          _ ≤ 4 * Λ * (12 * Λ ^ 3 * b_U ^ 2 * ‖X‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcA_le (by positivity)
          _ = 48 * Λ ^ 4 * b_U ^ 2 * ‖X‖ ^ 2 := by ring
          _ ≤ 49 * Λ ^ 4 * b_U ^ 2 * ‖X‖ ^ 2 := by
              have hnn2 : 0 ≤ Λ ^ 4 * b_U ^ 2 * ‖X‖ ^ 2 := by positivity
              linarith only [hnn2]
          _ = (7 * Λ ^ 2 * b_U * ‖X‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le h1_le h2_le
  have hdef_U_loc : ∀ {U_loc : SpacetimePt4 → Fin 4 → ℝ},
      (∀ μ : Fin 4, DifferentiableAt ℝ (fun r => U_loc r μ) q) →
      ((fun p => U_loc (patchPos4 Z p)) =ᶠ[nhds (s₁, y)] (fun p => patchFrame4 Z p 0)) →
      unitObserverDeformationNorm4 g4 U_loc q ≤ (8 * Λ * a)⁻¹ := by
    intro U_loc hU_diff hU_ev
    have hUq : U_loc q = U := hU_ev.eq_of_nhds
    have hΓ_sym : ∀ ρ α β : Fin 4, christoffel4 g4 q ρ α β = christoffel4 g4 q ρ β α :=
      fun ρ α β => christoffel4_symm hU_adm hvac.lorentzian (hcone_sub hq_s₁_cone) ρ α β
    have hdir_U : ∀ μ : Fin 4,
        ∑ α : Fin 4, U α * covDerivVec4 g4 U_loc q α μ = 0 := by
      intro μ
      have hcomp_fd : HasFDerivAt (fun p => U_loc (patchPos4 Z p) μ)
          ((fderiv ℝ (fun r => U_loc r μ) q).comp L_DE) (s₁, y) :=
        show HasFDerivAt ((fun r => U_loc r μ) ∘ patchPos4 Z) _ (s₁, y) from
          (hU_diff μ).hasFDerivAt.comp (s₁, y) hstrict_E.hasFDerivAt
      have hev_μ : (fun p => patchFrame4 Z p 0 μ) =ᶠ[nhds (s₁, y)]
          (fun p => U_loc (patchPos4 Z p) μ) := hU_ev.symm.mono fun _ hp => congrFun hp μ
      have hd_τ1 : HasDerivAt (fun τ => patchFrame4 Z (τ, y) 0 μ)
          (((fderiv ℝ (fun r => U_loc r μ) q).comp L_DE) (1, 0)) s₁ :=
        show HasDerivAt ((fun p => patchFrame4 Z p 0 μ) ∘ fun τ : ℝ => (τ, y)) _ s₁ from
          (hcomp_fd.congr_of_eventuallyEq hev_μ).comp_hasDerivAt s₁ hcurve_s
      have hd_τ2 : HasDerivAt (fun τ => patchFrame4 Z (τ, y) 0 μ)
          (- ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 q μ α β * U α * U β) s₁ := by
        have hd := (state20FrameComp 0 μ).hasFDerivAt.comp_hasDerivAt s₁ (hZ_ode (s₁, y) hp_s₁)
        have hval : (state20FrameComp 0 μ) (geodesicFrameSpray20 g4 (Z (s₁, y))) =
            - ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 q μ α β * U α * U β := by
          change state20Frame (geodesicFrameSpray20 g4 (Z (s₁, y))) 0 μ = _
          dsimp [geodesicFrameSpray20, q, U, patchPos4, patchFrame4]
          exact state20Frame_mkState20 _ _ 0 μ
        rwa [hval] at hd
      have h10_eq : L_DE (1, 0) = ∑ α : Fin 4, U α • basisE4 α := by
        ext α
        rw [hL_DE_apply 1 0 α, one_mul, piLp_sum_apply, Finset.sum_eq_single α]
        · simp [PiLp.smul_apply]
        · intro β _ hne; simp [PiLp.smul_apply, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ α)).elim
      have hpderiv_U : ∑ α : Fin 4, U α * pderivE4 α (fun r => U_loc r μ) q =
          - ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 q μ α β * U α * U β := by
        have hu := hd_τ1.unique hd_τ2
        rw [ContinuousLinearMap.comp_apply, h10_eq, map_sum] at hu
        rw [← hu]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      dsimp only [covDerivVec4]
      rw [hUq]
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hpderiv_U]
      have hassoc : (∑ α : Fin 4, U α * ∑ β : Fin 4, christoffel4 g4 q μ α β * U β) =
          ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g4 q μ α β * U α * U β := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      rw [hassoc]; ring
    have hdir_V : ∀ (i : Fin 3) (μ : Fin 4),
        ∑ α : Fin 4, patchVarVec4 Z (s₁, y) i α * covDerivVec4 g4 U_loc q α μ =
          patchCovDerivVar4 g4 Z (s₁, y) i μ := by
      intro i μ
      have hcomp_fd : HasFDerivAt (fun p => U_loc (patchPos4 Z p) μ)
          ((fderiv ℝ (fun r => U_loc r μ) q).comp L_DE) (s₁, y) :=
        show HasFDerivAt ((fun r => U_loc r μ) ∘ patchPos4 Z) _ (s₁, y) from
          (hU_diff μ).hasFDerivAt.comp (s₁, y) hstrict_E.hasFDerivAt
      have hev_μ : (fun p => patchFrame4 Z p 0 μ) =ᶠ[nhds (s₁, y)]
          (fun p => U_loc (patchPos4 Z p) μ) := hU_ev.symm.mono fun _ hp => congrFun hp μ
      have h0i_eq : L_DE (0, basisVec3 i) =
          ∑ α : Fin 4, patchVarVec4 Z (s₁, y) i α • basisE4 α := by
        apply PiLp.ext
        intro α
        rw [hL_DE_apply 0 (basisVec3 i) α, zero_mul, zero_add, piLp_sum_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single α]
          · simp [PiLp.smul_apply]
          · intro β _ hne; simp [PiLp.smul_apply, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ α)).elim
        · intro j _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hpderiv_V : ∑ α : Fin 4, patchVarVec4 Z (s₁, y) i α * pderivE4 α (fun r => U_loc r μ) q =
          fderiv ℝ (fun z => patchFrame4 Z (s₁, z) 0 μ) y (basisVec3 i) := by
        have h1 := (contDiffOn_spatial_fderiv3_top h𝒟_open (hfr_cd 0 μ) (basisVec3 i)).1 (s₁, y) hp_s₁
        have h2 := DFunLike.congr_fun
          ((hcomp_fd.congr_of_eventuallyEq hev_μ).fderiv) (0, basisVec3 i)
        rw [h1, h2, ContinuousLinearMap.comp_apply, h0i_eq, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      dsimp only [covDerivVec4, patchCovDerivVar4, q]
      rw [hUq]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hpderiv_V]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
      rw [hΓ_sym μ α β]; ring
    have heB_eq : ∀ (B : Fin 3) (α : Fin 4),
        patchFrame4 Z (s₁, y) (spatialIdx4 B) α =
          ∑ i : Fin 3, Js⁻¹ i B * patchVarVec4 Z (s₁, y) i α := by
      intro B α
      simp only [hvar_decomp (s₁, y) hp_s₁ _ α, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single B]
      · have h1 : ∑ i : Fin 3, Js⁻¹ i B * (Js B i * patchFrame4 Z (s₁, y) (spatialIdx4 B) α) =
            (∑ i : Fin 3, Js B i * Js⁻¹ i B) * patchFrame4 Z (s₁, y) (spatialIdx4 B) α := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i : Fin 3, Js B i * Js⁻¹ i B = 1 := by
          simpa [Matrix.mul_apply] using
            congrFun (congrFun (Matrix.mul_nonsing_inv Js hJ_unit) B) B
        rw [h1, h2, one_mul]
      · intro C _ hne
        have h1 : ∑ i : Fin 3, Js⁻¹ i B * (Js C i * patchFrame4 Z (s₁, y) (spatialIdx4 C) α) =
            (∑ i : Fin 3, Js C i * Js⁻¹ i B) * patchFrame4 Z (s₁, y) (spatialIdx4 C) α := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i : Fin 3, Js C i * Js⁻¹ i B = 0 := by
          have hm := congrFun (congrFun (Matrix.mul_nonsing_inv Js hJ_unit) C) B
          simpa [Matrix.mul_apply, hne] using hm
        rw [h1, h2, zero_mul]
      · intro h; exact (h (Finset.mem_univ B)).elim
    have hdir_eB : ∀ (B : Fin 3) (μ : Fin 4),
        ∑ α : Fin 4, patchFrame4 Z (s₁, y) (spatialIdx4 B) α * covDerivVec4 g4 U_loc q α μ =
          ∑ i : Fin 3, Js⁻¹ i B * patchCovDerivVar4 g4 Z (s₁, y) i μ := by
      intro B μ
      simp only [heB_eq B, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdir_V i μ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    obtain ⟨_, _, hFFt_q, _, _, hGU_quad_q, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian (hcone_sub hq_s₁_cone) (hZ_orth (s₁, y) hp_s₁)
    let F_fn : Fin 4 → Fin 4 → ℝ := fun α a => patchFrame4 Z (s₁, y) a α
    have hGinv_F : ∀ α β : Fin 4,
        unitObserverInv4 g4 q U α β = ∑ a : Fin 4, F_fn α a * F_fn β a := by
      intro α β
      have h : unitObserverInv4 g4 q U α β =
          ((Matrix.of F_fn) * (Matrix.of F_fn)ᵀ) α β :=
        congrFun (congrFun hFFt_q.symm α) β
      rw [Matrix.mul_apply] at h
      exact h
    have hdef_sq_eq :
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          unitObserverInv4 g4 q (U_loc q) α β *
            unitObserverMetric4 g4 q (U_loc q) μ ν *
            covDerivVec4 g4 U_loc q α μ *
            covDerivVec4 g4 U_loc q β ν) =
        frobNormSq3 (patchJacobiK3 g4 Z (s₁, y) * Js⁻¹) := by
      rw [hUq]
      simp only [hGinv_F]
      have hreord := quad_trace_frame_reord4 F_fn (fun μ ν => unitObserverMetric4 g4 q U μ ν)
        (fun α μ => covDerivVec4 g4 U_loc q α μ)
      have hmat_of : Matrix.of (fun μ ν => unitObserverMetric4 g4 q U μ ν) =
          unitObserverMetric4 g4 q U := by ext μ ν; rfl
      rw [hmat_of] at hreord
      rw [hreord]
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      rw [Fin.sum_univ_four, hs1, hs2, hs3]
      have ha0 : dotProduct (fun μ => ∑ α : Fin 4, F_fn α 0 * covDerivVec4 g4 U_loc q α μ)
            ((unitObserverMetric4 g4 q U).mulVec
              (fun ν => ∑ β : Fin 4, F_fn β 0 * covDerivVec4 g4 U_loc q β ν)) = 0 := by
        have hzero_vec : (fun μ => ∑ α : Fin 4, F_fn α 0 * covDerivVec4 g4 U_loc q α μ) = 0 := by
          ext μ; exact hdir_U μ
        rw [hzero_vec]; simp [dotProduct]
      have haB : ∀ B : Fin 3,
          dotProduct (fun μ => ∑ α : Fin 4, F_fn α (spatialIdx4 B) * covDerivVec4 g4 U_loc q α μ)
            ((unitObserverMetric4 g4 q U).mulVec
              (fun ν => ∑ β : Fin 4, F_fn β (spatialIdx4 B) * covDerivVec4 g4 U_loc q β ν)) =
          ∑ A : Fin 3, ((patchJacobiK3 g4 Z (s₁, y) * Js⁻¹) A B) ^ 2 := by
        intro B
        let wB : Fin 4 → ℝ := fun μ =>
          ∑ α : Fin 4, F_fn α (spatialIdx4 B) * covDerivVec4 g4 U_loc q α μ
        have hwB_eq : wB = fun μ => ∑ i : Fin 3, Js⁻¹ i B * patchCovDerivVar4 g4 Z (s₁, y) i μ := by
          ext μ; exact hdir_eB B μ
        have hq_wB : dotProduct wB ((unitObserverMetric4 g4 q U).mulVec wB) =
            (- dotProduct wB ((g4 q).mulVec U)) ^ 2 +
              ∑ A : Fin 3, (dotProduct wB ((g4 q).mulVec (patchFrame4 Z (s₁, y) (spatialIdx4 A)))) ^ 2 :=
          hGU_quad_q wB
        change dotProduct wB ((unitObserverMetric4 g4 q U).mulVec wB) = _
        rw [hq_wB]
        have hwB_U : dotProduct wB ((g4 q).mulVec U) = 0 := by
          rw [hwB_eq]
          have h1 : dotProduct (fun μ => ∑ i : Fin 3, Js⁻¹ i B * patchCovDerivVar4 g4 Z (s₁, y) i μ)
                ((g4 q).mulVec U) =
              ∑ i : Fin 3, Js⁻¹ i B * dotProduct (patchCovDerivVar4 g4 Z (s₁, y) i) ((g4 q).mulVec U) := by
            simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]; ring
          rw [h1]
          have hc_orth : ∀ i : Fin 3, dotProduct (patchCovDerivVar4 g4 Z (s₁, y) i) ((g4 q).mulVec U) = 0 :=
            fun i => hcov_orth_U (s₁, y) hp_s₁ i
          simp only [hc_orth, mul_zero, Finset.sum_const_zero]
        rw [hwB_U, neg_zero, sq, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun A _ => ?_
        congr 1
        rw [hwB_eq, Matrix.mul_apply]
        have hsym_p : ∀ μ ν : Fin 4,
            g4 (patchPos4 Z (s₁, y)) μ ν = g4 (patchPos4 Z (s₁, y)) ν μ := hsym_q
        dsimp only [patchJacobiK3, Matrix.of_apply, q]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_four,
          hsym_p 0 1, hsym_p 0 2, hsym_p 0 3, hsym_p 1 2, hsym_p 1 3, hsym_p 2 3]
        ring
      rw [ha0, zero_add, haB 0, haB 1, haB 2]
      dsimp only [frobNormSq3]
      simp only [Fin.sum_univ_three]
      ring
    unfold unitObserverDeformationNorm4
    rw [hdef_sq_eq]
    have hprod_le : frobNormSq3 (patchJacobiK3 g4 Z (s₁, y) * Js⁻¹) ≤ ((8 * Λ * a)⁻¹) ^ 2 := by
      calc frobNormSq3 (patchJacobiK3 g4 Z (s₁, y) * Js⁻¹)
          ≤ frobNormSq3 (patchJacobiK3 g4 Z (s₁, y)) * frobNormSq3 (Js⁻¹) :=
            frobNormSq3_mul_le _ _
        _ ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 * (12 * Λ) :=
            mul_le_mul hK_frob_s₁ hJinv_frob (frobNormSq3_nonneg _) (by positivity)
        _ ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 * (16 * Λ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hΛ]) (by positivity)
        _ = ((8 * Λ * a)⁻¹) ^ 2 := by field_simp [hΛ_pos.ne', ha_pos.ne']; ring
    exact le_trans (Real.sqrt_le_sqrt hprod_le) (by rw [Real.sqrt_sq (by positivity)])
  exact ⟨⟨DE_equiv, hstrict_E, hDE_symm_bound⟩, hdef_U_loc⟩

/-- **Stage-IIb Anchor Selection, Uniform Jacobi Nondegeneracy, Explicit `(DE)⁻¹`, and Uniform
`|∇U|_{G_U}` Bound (`exists_normal_jacobi_anchor_and_bounds`)**:
For every `Λ ≥ 2`, there exists `ε_jacobi > 0` (`ε_jacobi ≤ 1 / 10000`) depending **only** on `Λ`
such that for any 4D vacuum development `(M, dev)`, any `R > 0`, and any admissible shrinking-cone
window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` satisfying
`HasSmallLogDeformationAvg4 dev R Φ ε_jacobi`, there exist `C_boot ≥ 1`, a late anchor slice
`a ∈ (0, min R 1]` (`a * H(-a) ≤ ε_jacobi`), and the canonical `C^∞` normal geodesic + parallel-frame
patch `(𝒟_open, Z)` such that:
1. Stage-IIa exponential amplification `exp(max (200 * Λ) (256 * Λ ^ 3) * ∫ H) ≤ C_boot * (R / (-t₂)) ^ (1 / 10000)`
   and `C²` pointwise curvature decay `u_0(t) + u_1(t) + u_2(t) ≤ C_boot * (-t) ^ (-16 / 100)` hold;
2. `(𝒟_open, Z)` satisfies all properties of `exists_canonical_geodesic_patch20`;
3. along **every** geodesic ray `y ∈ closedBall 0 a`, `s₁ ≥ 0` with
   `∀ τ ∈ Icc 0 s₁, (τ, y) ∈ 𝒟_open ∧ patchPos4 Z (τ, y) ∈ shrinkingCone4 R`:
   * `s₁ < Λ * a`, `-a ≤ (patchPos4 Z (s₁, y)) 0 < 0`, and
     `1 ≤ b_U(s₁, y) ≤ C_boot * (R / (-(patchPos4 Z (s₁, y)) 0)) ^ (1 / 10000)`;
   * `(4 * Λ)⁻¹ * (∑ i, (w i)²) ≤ wᵀ h'(s₁, y) w ≤ 4 * Λ * (∑ i, (w i)²)` for all `w : Fin 3 → ℝ`,
     `(patchSyncMetric3 g4 Z (s₁, y)).PosDef`, `IsUnit (patchJacobiJ3 g4 Z (s₁, y)).det`,
     `frobNormSq3 (patchJacobiJ3 g4 Z (s₁, y)) ≤ 81 * Λ ^ 2`,
     `frobNormSq3 ((patchJacobiJ3 g4 Z (s₁, y))⁻¹) ≤ 12 * Λ`, and
     `frobNormSq3 (patchJacobiK3 g4 Z (s₁, y)) ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2`;
   * there exists `DE_equiv : (ℝ × Vec3) ≃L[ℝ] SpacetimePt4` with
     `HasStrictFDerivAt (patchPos4 Z) (DE_equiv : (ℝ × Vec3) →L[ℝ] SpacetimePt4) (s₁, y)`,
     `(DE_equiv.symm X).1 = - dotProduct (fun μ => X μ) ((g4 (patchPos4 Z (s₁, y))).mulVec (patchFrame4 Z (s₁, y) 0))`,
     and `‖DE_equiv.symm X‖ ≤ 7 * Λ ^ 2 * b_U(s₁, y) * ‖X‖` for all `X : SpacetimePt4`;
   * for any local observer field `U_loc : SpacetimePt4 → Fin 4 → ℝ` differentiable at
     `q := patchPos4 Z (s₁, y)` and agreeing with `patchFrame4 Z · 0` near `(s₁, y)` under
     `patchPos4 Z`, `unitObserverDeformationNorm4 g4 U_loc q ≤ (8 * Λ * a)⁻¹`. -/
theorem exists_normal_jacobi_anchor_and_bounds {Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) :
    let K_extra : ℝ := max (200 * Λ) (256 * Λ ^ 3)
    ∃ ε_jacobi : ℝ, 0 < ε_jacobi ∧ ε_jacobi ≤ (1 : ℝ) / 10000 ∧ ε_jacobi ≤ 1 / K_extra ∧
      ∀ {M : Type*} [TopologicalSpace M]
        (dev : VacuumDevelopment4 M) {R : ℝ} (_hR : 0 < R)
        {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
        HasSmallLogDeformationAvg4 dev R Φ ε_jacobi →
        let g4 := dev.pullbackMetric Φ
        ∃ (C_boot a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20),
          let Y_adm : Set Vec3 := {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
          1 ≤ C_boot ∧
          0 < a ∧ a ≤ R ∧ a ≤ 1 ∧
          a * windowDeformationMax4 dev Φ (-a) ≤ ε_jacobi ∧
          (∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
            Real.exp (K_extra * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
              C_boot * (R / (-t₂)) ^ ((1 : ℝ) / 10000)) ∧
          (∀ r : ℝ, 0 < r → r ≤ R →
            (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
              C_boot + ε_jacobi ^ 2 * Real.log (R / r)) ∧
          (∀ t : ℝ, -R ≤ t → t < 0 →
            sliceCurvMax4 g4 0 t + sliceCurvMax4 g4 1 t + sliceCurvMax4 g4 2 t ≤
              C_boot * (-t) ^ (-(16 : ℝ) / 100)) ∧
          IsOpen 𝒟_open ∧
          ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open ∧
          (∀ y ∈ Y_adm, ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 g4 a y) ∧
          (∀ y ∈ Metric.closedBall (0 : Vec3) a, y ∈ Y_adm) ∧
          (∀ p ∈ 𝒟_open,
            p.2 ∈ Y_adm ∧
            state20Pos (Z p) ∈ windowAdmOpen4 W ∧
            ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → (θ * p.1, p.2) ∈ 𝒟_open) ∧
          (∀ p ∈ 𝒟_open,
            HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 g4 (Z p)) p.1) ∧
          (∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
            dotProduct (state20Frame (Z p) b)
              ((g4 (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
              minkowskiMetric4 (state20Pos (Z p)) b c) ∧
          (∀ {y : Vec3} (_hy : y ∈ Y_adm) {s₁ : ℝ} (_hs₁ : 0 ≤ s₁) {z : ℝ → State20},
            z 0 = initState20 g4 a y →
            (∀ s ∈ Icc 0 s₁, state20Pos (z s) ∈ windowAdmOpen4 W) →
            (∀ s ∈ Icc 0 s₁, HasDerivWithinAt z (geodesicFrameSpray20 g4 (z s)) (Icc 0 s₁) s) →
            ∀ s ∈ Icc 0 s₁, (s, y) ∈ 𝒟_open ∧ Z (s, y) = z s) ∧
          (∀ {y : Vec3} (_hy : y ∈ Metric.closedBall (0 : Vec3) a)
             {r s₁ : ℝ} (_hr_pos : 0 < r) (_hr_le : r ≤ a) (_hs₁ : 0 < s₁),
            (∀ s ∈ Ico 0 s₁,
              (s, y) ∈ 𝒟_open ∧
              state20Pos (Z (s, y)) ∈ shrinkingCone4 R ∧
              (state20Pos (Z (s, y))) 0 ≤ -r) →
            (s₁, y) ∈ 𝒟_open ∧
            state20Pos (Z (s₁, y)) ∈ shrinkingCone4 R ∧
            (state20Pos (Z (s₁, y))) 0 ≤ -r) ∧
          (∀ {y : Vec3} (_hy : y ∈ Metric.closedBall (0 : Vec3) a)
             {s₁ : ℝ} (_hs₁ : 0 ≤ s₁),
            (∀ τ ∈ Icc 0 s₁, (τ, y) ∈ 𝒟_open ∧ patchPos4 Z (τ, y) ∈ shrinkingCone4 R) →
            let q := patchPos4 Z (s₁, y)
            let U := patchFrame4 Z (s₁, y) 0
            let b_U := - dotProduct U ((g4 q).mulVec (admObserverVec4 g4 q))
            s₁ < Λ * a ∧
            -a ≤ q 0 ∧ q 0 < 0 ∧
            1 ≤ b_U ∧
            b_U ≤ C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) ∧
            (∀ w : Fin 3 → ℝ,
              (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
                dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ∧
              dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ≤
                4 * Λ * (∑ i : Fin 3, (w i) ^ 2)) ∧
            (patchSyncMetric3 g4 Z (s₁, y)).PosDef ∧
            IsUnit (patchJacobiJ3 g4 Z (s₁, y)).det ∧
            frobNormSq3 (patchJacobiJ3 g4 Z (s₁, y)) ≤ 81 * Λ ^ 2 ∧
            frobNormSq3 ((patchJacobiJ3 g4 Z (s₁, y))⁻¹) ≤ 12 * Λ ∧
            frobNormSq3 (patchJacobiK3 g4 Z (s₁, y)) ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 ∧
            (∃ DE_equiv : (ℝ × Vec3) ≃L[ℝ] SpacetimePt4,
              HasStrictFDerivAt (patchPos4 Z) (DE_equiv : (ℝ × Vec3) →L[ℝ] SpacetimePt4) (s₁, y) ∧
              (∀ X : SpacetimePt4,
                (DE_equiv.symm X).1 = - dotProduct (fun μ => X μ) ((g4 q).mulVec U) ∧
                ‖DE_equiv.symm X‖ ≤ 7 * Λ ^ 2 * b_U * ‖X‖)) ∧
            (∀ {U_loc : SpacetimePt4 → Fin 4 → ℝ},
              (∀ μ : Fin 4, DifferentiableAt ℝ (fun r => U_loc r μ) q) →
              ((fun p => U_loc (patchPos4 Z p)) =ᶠ[nhds (s₁, y)] (fun p => patchFrame4 Z p 0)) →
              unitObserverDeformationNorm4 g4 U_loc q ≤ (8 * Λ * a)⁻¹)) := by
  intro K_extra
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hK_ge1 : (1 : ℝ) ≤ K_extra :=
    le_trans (by linarith : (1 : ℝ) ≤ 200 * Λ) (le_max_left _ _)
  obtain ⟨ε_jacobi, hε_pos, hε_le_δ, hε_le_invK, hboot⟩ :=
    exists_eps_pointwise_curv_bootstrap hΛ hK_ge1
  refine ⟨ε_jacobi, hε_pos, hε_le_δ, hε_le_invK, ?_⟩
  intro M _ dev R hR Φ W hsmall g4
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, _, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hadm_fields := contDiffOn_adm_fields4 hU_adm hg4_cd hvac.lorentzian
  have hdef_cont : ContinuousOn (observerDeformationNorm4 g4) (windowAdmOpen4 W) :=
    hadm_fields.2.2.2.2.2.2.2.mono fun p hp => ⟨hp, hp.2.det_pos⟩
  obtain ⟨C_boot, hCboot_1, hexp_amp, hmom, hanchor, hu012⟩ := hboot dev hR W hsmall
  let C_tidal : ℝ := 16 * Λ * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)
  have hCtidal_pos : 0 < C_tidal := by
    dsimp [C_tidal]
    have hR_pow : 0 < R ^ ((1 : ℝ) / 10000) := Real.rpow_pos_of_pos hR _
    positivity
  let r₁ : ℝ := min R (min 1 (1 / (2000 * Λ ^ 3 * C_tidal)))
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]
    exact lt_min hR (lt_min zero_lt_one (by positivity))
  have hr₁_le_R : r₁ ≤ R := min_le_left _ _
  have hr₁_le_1 : r₁ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₁_le_inv : r₁ ≤ 1 / (2000 * Λ ^ 3 * C_tidal) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨a, ha_pos, ha_lt_r₁, haH_le⟩ := hanchor r₁ hr₁_pos hr₁_le_R
  have ha_le_R : a ≤ R := le_trans ha_lt_r₁.le hr₁_le_R
  have ha_le_1 : a ≤ 1 := le_trans ha_lt_r₁.le hr₁_le_1
  have ha_tidal_le : 2000 * Λ ^ 3 * C_tidal * a ≤ 1 := by
    have h1 : a ≤ 1 / (2000 * Λ ^ 3 * C_tidal) := le_trans ha_lt_r₁.le hr₁_le_inv
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2000 * Λ ^ 3 * C_tidal)
    rwa [mul_one_div_cancel (by positivity)] at h2
  obtain ⟨𝒟_open, Z, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip⟩ :=
    exists_canonical_geodesic_patch20 dev hR hΛ W ha_pos ha_le_R
  let Y_adm : Set Vec3 := {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
  have hZ_adm : ∀ p ∈ 𝒟_open, state20Pos (Z p) ∈ windowAdmOpen4 W := fun p hp => (hZ_star p hp).2.1
  obtain ⟨hpos_cd, hfr_cd, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W a h𝒟_open hZ_cd hZ_zero hZ_adm
  obtain ⟨_, hcov_orth_U, hvar_orth_U, hvar_decomp, hsync_eq, hJ_s, hK_s⟩ :=
    patch_gauss_and_jacobi_ode dev W a h𝒟_open hZ_cd hZ_zero hZ_star hZ_ode hZ_orth
  refine ⟨C_boot, a, 𝒟_open, Z, hCboot_1, ha_pos, ha_le_R, ha_le_1, haH_le,
    hexp_amp, hmom, hu012, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip, ?_⟩
  intro y hy_cb s₁ hs₁ hray
  have hy_adm : y ∈ Y_adm := hball_Y y hy_cb
  obtain ⟨hp0_y, hfr0_y, hvar0_y, hcov0_y, hsync0_y⟩ := hinit0 y hy_adm
  have hp0_cone : mkSpacetimePt4 (-a) y ∈ shrinkingCone4 R :=
    ⟨by simp; linarith, by simp; linarith,
      by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy_cb⟩
  -- Apply `geodesicFrameSpray20_bU_bounds` along `[0, s₁]`.
  have hz0_pos : (state20Pos (Z (0, y))) 0 = -a := by
    change (patchPos4 Z (0, y)) 0 = -a; rw [hp0_y, mkSpacetimePt4_zero]
  have hz0_vel : state20Frame (Z (0, y)) 0 = admObserverVec4 g4 (state20Pos (Z (0, y))) := by
    change patchFrame4 Z (0, y) 0 = admObserverVec4 g4 (patchPos4 Z (0, y))
    rw [hp0_y, hfr0_y 0, initLorentzFrame4_zero]
  have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W ha_pos ha_le_R hs₁
    hz0_pos hz0_vel (fun τ hτ => (hray τ hτ).2)
    (fun τ hτ => (hZ_ode (τ, y) (hray τ hτ).1).hasDerivWithinAt)
  -- Proper-time monotonicity and `s₁ < Λ * a`.
  have hq0_mono : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Icc 0 s₁ → τ₂ ∈ Icc 0 s₁ → τ₁ ≤ τ₂ →
      τ₂ - τ₁ ≤ Λ * ((patchPos4 Z (τ₂, y)) 0 - (patchPos4 Z (τ₁, y)) 0) := by
    intro τ₁ τ₂ hτ₁ hτ₂ h12
    let φ_t : ℝ → ℝ := fun τ => Λ * (patchPos4 Z (τ, y)) 0 - τ
    have hφ_cont : ContinuousOn φ_t (Icc τ₁ τ₂) := by
      refine ContinuousOn.sub ?_ continuousOn_id
      refine continuousOn_const.mul ?_
      intro τ hτ
      have hc : τ ∈ Icc 0 s₁ := ⟨le_trans hτ₁.1 hτ.1, le_trans hτ.2 hτ₂.2⟩
      exact (((hb_all τ hc).2.2.2.2.1).mono (Icc_subset_Icc hτ₁.1 hτ₂.2)).continuousWithinAt
    have hφ_d : ∀ τ ∈ interior (Icc τ₁ τ₂),
        HasDerivWithinAt φ_t (Λ * (- dotProduct (patchFrame4 Z (τ, y) 0)
            ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
          admLapse4 g4 (patchPos4 Z (τ, y))) - 1) (interior (Icc τ₁ τ₂)) τ := by
      intro τ hτ
      have hc : τ ∈ Icc 0 s₁ :=
        ⟨le_trans hτ₁.1 (interior_subset hτ).1, le_trans (interior_subset hτ).2 hτ₂.2⟩
      have hd1 := ((hb_all τ hc).2.2.2.2.1).mono
        (Subset.trans interior_subset (Icc_subset_Icc hτ₁.1 hτ₂.2))
      exact (hd1.const_mul Λ).sub ((hasDerivAt_id τ).hasDerivWithinAt)
    have hφ_nn : ∀ τ ∈ interior (Icc τ₁ τ₂),
        0 ≤ Λ * (- dotProduct (patchFrame4 Z (τ, y) 0)
            ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
          admLapse4 g4 (patchPos4 Z (τ, y))) - 1 := by
      intro τ hτ
      have hc : τ ∈ Icc 0 s₁ :=
        ⟨le_trans hτ₁.1 (interior_subset hτ).1, le_trans (interior_subset hτ).2 hτ₂.2⟩
      obtain ⟨_, hb_eq_nU, _, hU0_ge, _, _⟩ := hb_all τ hc
      have hn_pos : 0 < admLapse4 g4 (state20Pos (Z (τ, y))) :=
        (hpt_adm (patchPos4 Z (τ, y)) (hcone_sub (hray τ hc).2)).1
      have hb_eq' : - dotProduct (patchFrame4 Z (τ, y) 0)
          ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) =
          admLapse4 g4 (state20Pos (Z (τ, y))) * state20Frame (Z (τ, y)) 0 0 := hb_eq_nU
      have hU0_ge' : Λ⁻¹ ≤ state20Frame (Z (τ, y)) 0 0 := hU0_ge
      change 0 ≤ Λ * (- dotProduct (patchFrame4 Z (τ, y) 0)
        ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
        admLapse4 g4 (state20Pos (Z (τ, y)))) - 1
      rw [hb_eq', mul_div_cancel_left₀ _ hn_pos.ne']
      have hm := mul_le_mul_of_nonneg_left hU0_ge' hΛ_pos.le
      rw [mul_inv_cancel₀ hΛ_pos.ne'] at hm
      linarith
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ₁ τ₂) hφ_cont hφ_d hφ_nn
      ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    dsimp [φ_t] at hle
    linarith
  have hq0_ge_a : ∀ τ ∈ Icc 0 s₁, -a ≤ (patchPos4 Z (τ, y)) 0 := by
    intro τ hτ
    have h1 := hq0_mono ⟨le_rfl, hs₁⟩ hτ hτ.1
    rw [hp0_y, mkSpacetimePt4_zero] at h1
    have h2 : 0 ≤ Λ * ((patchPos4 Z (τ, y)) 0 - (-a)) := by linarith [hτ.1]
    have h3 := nonneg_of_mul_nonneg_right h2 hΛ_pos
    linarith
  have hs₁_lt : s₁ < Λ * a := by
    have h1 := hq0_mono ⟨le_rfl, hs₁⟩ ⟨hs₁, le_rfl⟩ hs₁
    rw [hp0_y, mkSpacetimePt4_zero] at h1
    have hq_neg : (patchPos4 Z (s₁, y)) 0 < 0 := (hray s₁ ⟨hs₁, le_rfl⟩).2.2.1
    have hmul_lt : Λ * ((patchPos4 Z (s₁, y)) 0 - (-a)) < Λ * a := by
      have : (patchPos4 Z (s₁, y)) 0 - (-a) < a := by linarith
      exact mul_lt_mul_of_pos_left this hΛ_pos
    linarith
  -- Uniform `b_U^4` bound along `[0, s₁]` from Stage-IIa exponential amplification.
  have hb4_bound : ∀ τ ∈ Icc 0 s₁,
      let qτ := patchPos4 Z (τ, y)
      let bτ := - dotProduct (patchFrame4 Z (τ, y) 0) ((g4 qτ).mulVec (admObserverVec4 g4 qτ))
      1 ≤ bτ ∧ bτ ^ 4 ≤ C_boot * (R / (-qτ 0)) ^ ((1 : ℝ) / 10000) := by
    intro τ hτ qτ bτ
    obtain ⟨_, _, hb1, _, _, hb_exp⟩ := hb_all τ hτ
    have hqτ_cone := (hray τ hτ).2
    have hqτ_ge : -a ≤ qτ 0 := hq0_ge_a τ hτ
    have hqτ_lt : qτ 0 < 0 := hqτ_cone.2.1
    obtain ⟨_, hH_nn, _⟩ :=
      continuousOn_windowDeformationMax4 dev W (neg_pos.mpr hqτ_lt) (by linarith [hqτ_cone.1])
    have hint_nn : 0 ≤ ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t :=
      intervalIntegral.integral_nonneg hqτ_ge fun t ht =>
        hH_nn t ⟨by linarith [ht.1], by simpa using ht.2⟩
    have h8K : 8 * Λ ≤ K_extra :=
      le_trans (by linarith : 8 * Λ ≤ 200 * Λ) (le_max_left _ _)
    have hb4_exp : bτ ^ 4 ≤ Real.exp (K_extra * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t) := by
      have h1 : bτ ^ 4 ≤ (Real.exp (2 * Λ * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hb_exp 4
      rw [← Real.exp_nat_mul] at h1
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have h8_eq : ((4 : ℕ) : ℝ) * (2 * Λ * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t) =
          (8 * Λ) * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t := by push_cast; ring
      rw [h8_eq]
      exact mul_le_mul_of_nonneg_right h8K hint_nn
    exact ⟨hb1, le_trans hb4_exp (hexp_amp (-a) (qτ 0) (by linarith) hqτ_ge hqτ_lt)⟩
  -- Initial bounds on `J(0, y)` and `K(0, y)` at `s = 0`.
  let J_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ => patchJacobiJ3 g4 Z (τ, y)
  let K_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ => patchJacobiK3 g4 Z (τ, y)
  let R_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ => patchTidalR3 g4 Z (τ, y)
  have hJ0_frob : frobNormSq3 (J_fn 0) ≤ 3 * Λ := by
    have h0_in : ((0 : ℝ), y) ∈ 𝒟_open := (hZ_zero y hy_adm).1
    have hJtJ : (J_fn 0)ᵀ * J_fn 0 = admSpatialBlock4 g4 (mkSpacetimePt4 (-a) y) := by
      dsimp [J_fn]; rw [← hsync_eq (0, y) h0_in, hsync0_y]
    have hcol : ∀ i : Fin 3, ∑ A : Fin 3, (J_fn 0 A i) ^ 2 ≤ Λ := by
      intro i
      let wi : Vec3 := basisVec3 i
      have hwi_norm : ‖wi‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
        · simp [wi]
        · intro j _ hne; simp [wi, hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hsp := (W.spatial_metric_bounds (mkSpacetimePt4 (-a) y) hp0_cone wi).2
      rw [hwi_norm, mul_one, ← hJtJ] at hsp
      have hquad : dotProduct (fun j => wi j) (((J_fn 0)ᵀ * J_fn 0).mulVec (fun j => wi j)) =
          ∑ A : Fin 3, (J_fn 0 A i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          wi, basisVec3_apply_eq, Fin.sum_univ_three]
        fin_cases i <;> simp [sq]
      rwa [hquad] at hsp
    dsimp [frobNormSq3]
    rw [Finset.sum_comm]
    calc ∑ i : Fin 3, ∑ A : Fin 3, (J_fn 0 A i) ^ 2
        ≤ ∑ _i : Fin 3, Λ := Finset.sum_le_sum fun i _ => hcol i
      _ = 3 * Λ := by simp
  have hK0_frob : Real.sqrt (frobNormSq3 (K_fn 0)) ≤ 2 * Λ * windowDeformationMax4 dev Φ (-a) := by
    let p₀ := mkSpacetimePt4 (-a) y
    have h0_in : ((0 : ℝ), y) ∈ 𝒟_open := (hZ_zero y hy_adm).1
    have hsym0 := hvac.lorentzian.symm p₀ hy_adm
    have hh0 : (admSpatialBlock4 g4 p₀).PosDef := W.spatial_posDef p₀ hp0_cone
    have hn0 := (hpt_adm p₀ hy_adm).1
    have hcovec0 := (admObserverCovec4_eq_and_unit g4 p₀ hsym0 hh0 hn0).1
    obtain ⟨_, hF0_det, hF0_FFt, hF0_FtGF, _, hGU_quad0, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian (hZ_adm (0, y) h0_in)
        (hZ_orth (0, y) h0_in)
    have hp0_eq : patchPos4 Z (0, y) = p₀ := hp0_y
    have hU0_eq : patchFrame4 Z (0, y) 0 = admObserverVec4 g4 p₀ := by
      rw [hfr0_y 0, initLorentzFrame4_zero]
    let F₀ : Matrix (Fin 4) (Fin 4) ℝ := fun μ b => patchFrame4 Z (0, y) b μ
    have hF0_inv : F₀ * F₀⁻¹ = 1 := Matrix.mul_nonsing_inv F₀ hF0_det
    have hGT_eq0 : observerRiemannianMetric4 g4 p₀ = (F₀⁻¹)ᵀ * F₀⁻¹ := by
      have h1 : F₀ᵀ * observerRiemannianMetric4 g4 p₀ * F₀ = 1 := by
        have h := hF0_FtGF
        change F₀ᵀ * unitObserverMetric4 g4 (patchPos4 Z (0, y)) (patchFrame4 Z (0, y) 0) * F₀ = 1 at h
        rw [hp0_eq, hU0_eq, unitObserverMetric4_eq_observerRiemannianMetric4] at h
        exact h
      have hF0_invT : (F₀ᵀ)⁻¹ * F₀ᵀ = 1 := by
        rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, hF0_inv, Matrix.transpose_one]
      calc observerRiemannianMetric4 g4 p₀
          = ((F₀ᵀ)⁻¹ * F₀ᵀ) * observerRiemannianMetric4 g4 p₀ * (F₀ * F₀⁻¹) := by
              rw [hF0_invT, hF0_inv, Matrix.one_mul, Matrix.mul_one]
        _ = (F₀ᵀ)⁻¹ * (F₀ᵀ * observerRiemannianMetric4 g4 p₀ * F₀) * F₀⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (F₀⁻¹)ᵀ * F₀⁻¹ := by
              rw [h1, Matrix.mul_one, Matrix.transpose_nonsing_inv]
    have hGT_inv_eq0 : observerRiemannianInv4 g4 p₀ = F₀ * F₀ᵀ := by
      have h := hF0_FFt
      change F₀ * F₀ᵀ = unitObserverInv4 g4 (patchPos4 Z (0, y)) (patchFrame4 Z (0, y) 0) at h
      rw [hp0_eq, hU0_eq, unitObserverInv4_eq_observerRiemannianInv4] at h
      exact h.symm
    let NablaT : Matrix (Fin 4) (Fin 4) ℝ :=
      fun μ α => covDerivVec4 g4 (admObserverVec4 g4) p₀ α μ
    let M_mat : Matrix (Fin 4) (Fin 4) ℝ := F₀⁻¹ * NablaT * F₀
    have hM_frob : ∑ b : Fin 4, ∑ c : Fin 4, (M_mat b c) ^ 2 =
        observerDeformationNormSq4 g4 p₀ := by
      calc (∑ b : Fin 4, ∑ c : Fin 4, (M_mat b c) ^ 2)
          = (M_matᵀ * M_mat).trace := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
              exact Finset.sum_comm
        _ = (F₀ᵀ * NablaTᵀ * ((F₀⁻¹)ᵀ * F₀⁻¹) * NablaT * F₀).trace := by
              dsimp [M_mat]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((F₀ * F₀ᵀ) * (NablaTᵀ * observerRiemannianMetric4 g4 p₀ * NablaT)).trace := by
              rw [← hGT_eq0]
              have hcyc := Matrix.trace_mul_comm
                (F₀ᵀ * NablaTᵀ * observerRiemannianMetric4 g4 p₀ * NablaT) F₀
              rw [hcyc]; simp only [Matrix.mul_assoc]
        _ = (observerRiemannianInv4 g4 p₀ *
              (NablaTᵀ * observerRiemannianMetric4 g4 p₀ * NablaT)).trace := by
              rw [hGT_inv_eq0]
        _ = observerDeformationNormSq4 g4 p₀ := by
              have hGT_sym : ∀ μ ν : Fin 4,
                  observerRiemannianMetric4 g4 p₀ ν μ = observerRiemannianMetric4 g4 p₀ μ ν := by
                intro μ ν
                unfold observerRiemannianMetric4
                dsimp only [Matrix.of_apply]
                have hg_sym : g4 p₀ ν μ = g4 p₀ μ ν := congrFun (congrFun hsym0.eq μ) ν
                rw [hg_sym]; ring
              unfold observerDeformationNormSq4
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
                Finset.mul_sum, Finset.sum_mul]
              dsimp only [NablaT]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
              rw [hGT_sym μ ν]; ring
    have hcol_K0 : ∀ i : Fin 3,
        ∑ A : Fin 3, (K_fn 0 A i) ^ 2 ≤ Λ * observerDeformationNormSq4 g4 p₀ := by
      intro i
      let vi : Fin 4 → ℝ := fun α => basisE4 (spatialIdx4 i) α
      let wi : Fin 4 → ℝ := NablaT.mulVec vi
      have hwi_eq : wi = patchCovDerivVar4 g4 Z (0, y) i := by
        ext ρ
        rw [hcov0_y i ρ]
        dsimp [wi, NablaT, Matrix.mulVec, dotProduct, vi]
        rw [Finset.sum_eq_single (spatialIdx4 i)]
        · simp only [basisE4_apply_eq, ↓reduceIte, mul_one]; rfl
        · intro α _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hKA_le : ∑ A : Fin 3, (K_fn 0 A i) ^ 2 ≤
          dotProduct wi ((observerRiemannianMetric4 g4 p₀).mulVec wi) := by
        have hq := hGU_quad0 wi
        change dotProduct wi
            ((unitObserverMetric4 g4 (patchPos4 Z (0, y)) (patchFrame4 Z (0, y) 0)).mulVec wi) =
          (- dotProduct wi ((g4 (patchPos4 Z (0, y))).mulVec (patchFrame4 Z (0, y) 0))) ^ 2 +
            ∑ A : Fin 3,
              (dotProduct wi ((g4 (patchPos4 Z (0, y))).mulVec
                (patchFrame4 Z (0, y) (spatialIdx4 A)))) ^ 2 at hq
        rw [hp0_eq, hU0_eq, unitObserverMetric4_eq_observerRiemannianMetric4] at hq
        have hsum_eq : ∑ A : Fin 3,
            (dotProduct wi ((g4 p₀).mulVec (patchFrame4 Z (0, y) (spatialIdx4 A)))) ^ 2 =
            ∑ A : Fin 3, (K_fn 0 A i) ^ 2 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          congr 1
          dsimp [K_fn, patchJacobiK3]
          rw [hp0_eq, ← hwi_eq]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
          have h1 : g4 p₀ ν μ = g4 p₀ μ ν := congrFun (congrFun hsym0.eq μ) ν
          rw [h1]; ring
        rw [hsum_eq] at hq
        linarith [sq_nonneg (- dotProduct wi ((g4 p₀).mulVec (admObserverVec4 g4 p₀)))]
      have hwi_GT : dotProduct wi ((observerRiemannianMetric4 g4 p₀).mulVec wi) ≤
          dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) *
            observerDeformationNormSq4 g4 p₀ := by
        let ci : Fin 4 → ℝ := F₀⁻¹.mulVec vi
        have hvi_norm : dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) =
            ∑ c : Fin 4, (ci c) ^ 2 := by
          have hq1 := matrix4_quad_mul_eq F₀⁻¹ 1 vi vi
          rw [Matrix.mul_one] at hq1
          rw [hGT_eq0, ← hq1, Matrix.one_mulVec]
          simp [dotProduct, ci, sq]
        have hwi_norm : dotProduct wi ((observerRiemannianMetric4 g4 p₀).mulVec wi) =
            ∑ b : Fin 4, ((M_mat.mulVec ci) b) ^ 2 := by
          have hMc : M_mat.mulVec ci = F₀⁻¹.mulVec wi := by
            dsimp [M_mat, ci, wi]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hF0_inv, Matrix.mul_one]
          have hq1 := matrix4_quad_mul_eq F₀⁻¹ 1 wi wi
          rw [Matrix.mul_one] at hq1
          rw [hGT_eq0, ← hq1, Matrix.one_mulVec, ← hMc]
          simp [dotProduct, sq]
        rw [hwi_norm, hvi_norm, ← hM_frob]
        calc ∑ b : Fin 4, ((M_mat.mulVec ci) b) ^ 2
            ≤ ∑ b : Fin 4, (∑ c : Fin 4, (M_mat b c) ^ 2) * (∑ c : Fin 4, (ci c) ^ 2) := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [Matrix.mulVec, dotProduct]
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => M_mat b c) ci
          _ = (∑ c : Fin 4, (ci c) ^ 2) * (∑ b : Fin 4, ∑ c : Fin 4, (M_mat b c) ^ 2) := by
              rw [← Finset.sum_mul, mul_comm]
      have hvi_GT_le : dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) ≤ Λ := by
        have h1 : dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) =
            admSpatialBlock4 g4 p₀ i i := by
          unfold observerRiemannianMetric4 admSpatialBlock4
          have h0 : vi 0 = 0 := by simp [vi, (spatialIdx4_ne_zero i).symm]
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four,
            hcovec0 1, hcovec0 2, hcovec0 3, h0, mul_zero, zero_mul]
          dsimp [vi]
          fin_cases i <;> simp [spatialIdx4]
        rw [h1]
        let bi3 : Vec3 := basisVec3 i
        have hbi_norm : ‖bi3‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
          · simp [bi3]
          · intro j _ hne; simp [bi3, hne]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hsp := (W.spatial_metric_bounds p₀ hp0_cone bi3).2
        rw [hbi_norm, mul_one] at hsp
        have hdiag : dotProduct (fun j => bi3 j)
            ((admSpatialBlock4 g4 p₀).mulVec (fun j => bi3 j)) = admSpatialBlock4 g4 p₀ i i := by
          simp only [dotProduct, Matrix.mulVec, bi3, basisVec3_apply_eq, Fin.sum_univ_three]
          fin_cases i <;> simp
        rwa [← hdiag]
      exact le_trans hKA_le
        (le_trans hwi_GT (mul_le_mul_of_nonneg_right hvi_GT_le
          (by rw [← hM_frob]; exact Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hH_ge0 : observerDeformationNorm4 g4 p₀ ≤ windowDeformationMax4 dev Φ (-a) := by
      unfold windowDeformationMax4
      have hc_slice : ContinuousOn
          (fun x : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 (-a) x))
          (Metric.closedBall (0 : Vec3) (- (-a))) :=
        hdef_cont.comp (contDiff_mkSpacetimePt4_slice (-a)).continuous.continuousOn fun x hx =>
          hcone_sub ⟨by simp; linarith, by simp; linarith,
            by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hx⟩
      have hbdd : BddAbove ((fun x : Vec3 =>
          observerDeformationNorm4 g4 (mkSpacetimePt4 (-a) x)) ''
            Metric.closedBall (0 : Vec3) (- (-a))) :=
        ((isCompact_closedBall (0 : Vec3) (- (-a))).image_of_continuousOn hc_slice).bddAbove
      exact le_csSup hbdd ⟨y, by simpa using hy_cb, rfl⟩
    have hdef_sq_le : observerDeformationNormSq4 g4 p₀ ≤ (windowDeformationMax4 dev Φ (-a)) ^ 2 := by
      have hnn : 0 ≤ observerDeformationNormSq4 g4 p₀ := by
        rw [← hM_frob]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hH_ge0 2
      rwa [Real.sq_sqrt hnn] at h1
    have hH_nn0 : 0 ≤ windowDeformationMax4 dev Φ (-a) :=
      le_trans (Real.sqrt_nonneg _) hH_ge0
    have hK0_sq_le : frobNormSq3 (K_fn 0) ≤ (2 * Λ * windowDeformationMax4 dev Φ (-a)) ^ 2 := by
      dsimp [frobNormSq3]
      rw [Finset.sum_comm]
      have hsum3 : ∑ i : Fin 3, ∑ A : Fin 3, (K_fn 0 A i) ^ 2 ≤
          3 * Λ * observerDeformationNormSq4 g4 p₀ := by
        calc ∑ i : Fin 3, ∑ A : Fin 3, (K_fn 0 A i) ^ 2
            ≤ ∑ _i : Fin 3, Λ * observerDeformationNormSq4 g4 p₀ :=
              Finset.sum_le_sum fun i _ => hcol_K0 i
          _ = 3 * Λ * observerDeformationNormSq4 g4 p₀ := by simp [mul_assoc]
      have h3le4 : 3 * Λ ≤ 4 * Λ ^ 2 := by nlinarith only [hΛ]
      calc ∑ i : Fin 3, ∑ A : Fin 3, (K_fn 0 A i) ^ 2
          ≤ 3 * Λ * (windowDeformationMax4 dev Φ (-a)) ^ 2 :=
            le_trans hsum3 (mul_le_mul_of_nonneg_left hdef_sq_le (by positivity))
        _ ≤ 4 * Λ ^ 2 * (windowDeformationMax4 dev Φ (-a)) ^ 2 :=
            mul_le_mul_of_nonneg_right h3le4 (sq_nonneg _)
        _ = (2 * Λ * windowDeformationMax4 dev Φ (-a)) ^ 2 := by ring
    exact le_trans (Real.sqrt_le_sqrt hK0_sq_le)
      (by rw [Real.sqrt_sq (mul_nonneg (by positivity) hH_nn0)])
  -- Barrier function `Ψ` along `[0, s₁]`.
  let F_anti : ℝ → ℝ := fun t => - ((100 : ℝ) / 83) * (-t) ^ ((83 : ℝ) / 100)
  let Ψ : ℝ → ℝ := fun τ => F_anti ((patchPos4 Z (τ, y)) 0) - F_anti (-a)
  have hΨ_zero : Ψ 0 = 0 := by
    dsimp [Ψ]; rw [hp0_y, mkSpacetimePt4_zero, sub_self]
  have hΨ_bounds : ∀ τ ∈ Icc 0 s₁, 0 ≤ Ψ τ ∧ Ψ τ ≤ 2 := by
    intro τ hτ
    have hq_ge : -a ≤ (patchPos4 Z (τ, y)) 0 := hq0_ge_a τ hτ
    have hq_lt : (patchPos4 Z (τ, y)) 0 < 0 := (hray τ hτ).2.2.1
    have h_pos1 : 0 < -(patchPos4 Z (τ, y)) 0 := neg_pos.mpr hq_lt
    have h_le_a : -(patchPos4 Z (τ, y)) 0 ≤ a := by linarith
    have hrpow_le : (-(patchPos4 Z (τ, y)) 0) ^ ((83 : ℝ) / 100) ≤ a ^ ((83 : ℝ) / 100) :=
      Real.rpow_le_rpow h_pos1.le h_le_a (by norm_num)
    have ha_pow_le1 : a ^ ((83 : ℝ) / 100) ≤ 1 :=
      Real.rpow_le_one ha_pos.le ha_le_1 (by norm_num)
    have hrpow_nn : 0 ≤ (-(patchPos4 Z (τ, y)) 0) ^ ((83 : ℝ) / 100) :=
      Real.rpow_nonneg h_pos1.le _
    dsimp [Ψ, F_anti]
    rw [neg_neg]
    exact ⟨by linarith, by linarith⟩
  let dΨ_fn : ℝ → ℝ := fun τ =>
    (-(patchPos4 Z (τ, y)) 0) ^ (-(17 : ℝ) / 100) *
      (- dotProduct (patchFrame4 Z (τ, y) 0)
          ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
        admLapse4 g4 (patchPos4 Z (τ, y)))
  have hΨ_deriv : ∀ τ ∈ Icc 0 s₁,
      0 ≤ dΨ_fn τ ∧
      HasDerivWithinAt Ψ (dΨ_fn τ) (Icc 0 s₁) τ ∧
      Real.sqrt (frobNormSq3 (R_fn τ)) ≤ C_tidal * dΨ_fn τ := by
    intro τ hτ
    let qτ := patchPos4 Z (τ, y)
    let bτ := - dotProduct (patchFrame4 Z (τ, y) 0) ((g4 qτ).mulVec (admObserverVec4 g4 qτ))
    have hq_cone := (hray τ hτ).2
    have hq_lt : qτ 0 < 0 := hq_cone.2.1
    have hq_ge : -a ≤ qτ 0 := hq0_ge_a τ hτ
    have h_pos1 : 0 < -qτ 0 := neg_pos.mpr hq_lt
    have h_le1 : -qτ 0 ≤ 1 := by linarith [ha_le_1]
    obtain ⟨hb1, hb4⟩ := hb4_bound τ hτ
    have hn_pos := (hpt_adm qτ (hcone_sub hq_cone)).1
    have hdΨ_nn : 0 ≤ dΨ_fn τ := by
      dsimp [dΨ_fn]
      exact mul_nonneg (Real.rpow_nonneg h_pos1.le _)
        (div_nonneg (le_trans zero_le_one hb1) hn_pos.le)
    have hF_d : HasDerivAt F_anti ((-qτ 0) ^ (-(17 : ℝ) / 100)) (qτ 0) := by
      have hneg_id : HasDerivAt (fun t : ℝ => -t) (-1) (qτ 0) := (hasDerivAt_id (qτ 0)).neg
      have hm := (hneg_id.rpow_const
        (p := (83 : ℝ) / 100) (Or.inl h_pos1.ne')).const_mul (- ((100 : ℝ) / 83))
      refine hm.congr_deriv ?_
      have hexp : (83 : ℝ) / 100 - 1 = -(17 : ℝ) / 100 := by norm_num
      rw [hexp]; ring
    have hq0_d := (hb_all τ hτ).2.2.2.2.1
    have hΨ_d : HasDerivWithinAt Ψ (dΨ_fn τ) (Icc 0 s₁) τ :=
      (hF_d.comp_hasDerivWithinAt τ hq0_d).sub_const (F_anti (-a))
    refine ⟨hdΨ_nn, hΨ_d, ?_⟩
    have horth_τ := hZ_orth (τ, y) (hray τ hτ).1
    have hR_frob := patchTidalR3_frob_le dev W hq_cone horth_τ (lt_of_lt_of_le zero_lt_one hb1)
    have hu0_le : sliceCurvMax4 g4 0 (qτ 0) ≤ C_boot * (-qτ 0) ^ (-(16 : ℝ) / 100) := by
      have hsum := hu012 (qτ 0) hq_cone.1 hq_lt
      have h1nn := sliceCurvMax4_nonneg dev W 1 ⟨hq_cone.1, hq_lt⟩
      have h2nn := sliceCurvMax4_nonneg dev W 2 ⟨hq_cone.1, hq_lt⟩
      linarith
    have hdiv_rpow : (R / (-qτ 0)) ^ ((1 : ℝ) / 10000) =
        R ^ ((1 : ℝ) / 10000) * (-qτ 0) ^ (-(1 : ℝ) / 10000) := by
      rw [div_eq_mul_inv, Real.mul_rpow hR.le (inv_nonneg.mpr h_pos1.le),
        Real.inv_rpow h_pos1.le, ← Real.rpow_neg h_pos1.le]
      norm_num
    have hpow_prod : (-qτ 0) ^ (-(1 : ℝ) / 10000) * (-qτ 0) ^ (-(16 : ℝ) / 100) ≤
        (-qτ 0) ^ (-(17 : ℝ) / 100) := by
      rw [← Real.rpow_add h_pos1]
      have hle_one : (-qτ 0) ^ ((99 : ℝ) / 10000) ≤ 1 :=
        Real.rpow_le_one h_pos1.le h_le1 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hle_one
        (Real.rpow_nonneg h_pos1.le (-(17 : ℝ) / 100))
      rw [← Real.rpow_add h_pos1, one_mul] at hmul
      convert hmul using 2; norm_num
    have hn_le : admLapse4 g4 qτ ≤ Λ := (W.lapse_bounds qτ hq_cone).2.2
    have h1_le_speed : 1 ≤ Λ * (bτ / admLapse4 g4 qτ) := by
      have hdiv_ge : Λ⁻¹ ≤ bτ / admLapse4 g4 qτ := by
        rw [inv_eq_one_div]
        exact div_le_div₀ (le_trans zero_le_one hb1) hb1 hn_pos hn_le
      have hm := mul_le_mul_of_nonneg_left hdiv_ge hΛ_pos.le
      rwa [mul_inv_cancel₀ hΛ_pos.ne'] at hm
    have hR_step1 : Real.sqrt (frobNormSq3 (R_fn τ)) ≤
        (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100) := by
      have h1 : 16 * bτ ^ 4 * sliceCurvMax4 g4 0 (qτ 0) ≤
          16 * (C_boot * (R / (-qτ 0)) ^ ((1 : ℝ) / 10000)) *
            (C_boot * (-qτ 0) ^ (-(16 : ℝ) / 100)) := by
        have hm1 := mul_le_mul hb4 hu0_le
          (sliceCurvMax4_nonneg dev W 0 ⟨hq_cone.1, hq_lt⟩) (by positivity)
        linarith
      rw [hdiv_rpow] at h1
      calc Real.sqrt (frobNormSq3 (R_fn τ))
          ≤ 16 * (C_boot * (R ^ ((1 : ℝ) / 10000) * (-qτ 0) ^ (-(1 : ℝ) / 10000))) *
              (C_boot * (-qτ 0) ^ (-(16 : ℝ) / 100)) := le_trans hR_frob h1
        _ = (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) *
              ((-qτ 0) ^ (-(1 : ℝ) / 10000) * (-qτ 0) ^ (-(16 : ℝ) / 100)) := by ring
        _ ≤ (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left hpow_prod (by positivity)
    calc Real.sqrt (frobNormSq3 (R_fn τ))
        ≤ (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100) := hR_step1
      _ ≤ ((16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100)) *
            (Λ * (bτ / admLapse4 g4 qτ)) :=
          le_mul_of_one_le_right (by
            have hpow_nn := Real.rpow_nonneg h_pos1.le (-(17 : ℝ) / 100)
            have hR_nn := Real.rpow_nonneg hR.le ((1 : ℝ) / 10000)
            positivity) h1_le_speed
      _ = C_tidal * dΨ_fn τ := by
          dsimp [C_tidal, dΨ_fn, qτ, bτ]; ring
  -- Invoke standalone `jacobi_lyapunov_matrix3_bounds` on `[0, s₁]`.
  have hJ0_quad : ∀ w : Fin 3 → ℝ,
      Λ⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) ∧
      dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) ≤ Λ * (∑ i : Fin 3, (w i) ^ 2) := by
    intro w
    have h0_in : ((0 : ℝ), y) ∈ 𝒟_open := (hZ_zero y hy_adm).1
    have hJtJ : (J_fn 0)ᵀ * J_fn 0 = admSpatialBlock4 g4 (mkSpacetimePt4 (-a) y) := by
      dsimp only [J_fn]; rw [← hsync_eq (0, y) h0_in, hsync0_y]
    rw [hJtJ]
    let w_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm w
    have hw_sq : ‖w_euc‖ ^ 2 = ∑ i : Fin 3, (w i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    have hbds := W.spatial_metric_bounds (mkSpacetimePt4 (-a) y) hp0_cone w_euc
    rwa [hw_sq] at hbds
  have haH_K : a * windowDeformationMax4 dev Φ (-a) ≤ (256 * Λ ^ 3)⁻¹ := by
    have h256 : 256 * Λ ^ 3 ≤ K_extra := le_max_right _ _
    have hinv : 1 / K_extra ≤ (256 * Λ ^ 3)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) h256
    exact le_trans haH_le (le_trans hε_le_invK hinv)
  obtain ⟨hsync_bounds_J, hsync_posDef_J, hJ_unit, hJ_frob_s₁, hJinv_vec, hJinv_frob, hK_frob_s₁⟩ :=
    jacobi_lyapunov_matrix3_bounds hΛ ha_pos hs₁ hs₁_lt hCtidal_pos haH_K ha_tidal_le
      hJ0_frob hJ0_quad hK0_frob hΨ_zero hΨ_bounds hΨ_deriv
      (fun τ hτ A i => hJ_s (τ, y) (hray τ hτ).1 A i)
      (fun τ hτ A i => hK_s (τ, y) (hray τ hτ).1 A i)
  have hp_s₁ := (hray s₁ ⟨hs₁, le_rfl⟩).1
  have hq_s₁_cone := (hray s₁ ⟨hs₁, le_rfl⟩).2
  have hsync_bounds : ∀ w : Fin 3 → ℝ,
      (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
        dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ∧
      dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ≤
        4 * Λ * (∑ i : Fin 3, (w i) ^ 2) := by
    intro w; rw [hsync_eq (s₁, y) hp_s₁]; exact hsync_bounds_J w
  have hsync_posDef : (patchSyncMetric3 g4 Z (s₁, y)).PosDef := by
    rw [hsync_eq (s₁, y) hp_s₁]; exact hsync_posDef_J
  -- Invoke standalone `patch_DE_equiv_and_deformation_bound` at `(s₁, y)`.
  obtain ⟨hb1_s₁, hb4_s₁⟩ := hb4_bound s₁ ⟨hs₁, le_rfl⟩
  have hb_s₁_le :
      - dotProduct (patchFrame4 Z (s₁, y) 0)
          ((g4 (patchPos4 Z (s₁, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (s₁, y)))) ≤
        C_boot * (R / (-(patchPos4 Z (s₁, y)) 0)) ^ ((1 : ℝ) / 10000) := by
    let b_val := - dotProduct (patchFrame4 Z (s₁, y) 0)
      ((g4 (patchPos4 Z (s₁, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (s₁, y))))
    have hb1' : 1 ≤ b_val := hb1_s₁
    have h14 : b_val ≤ b_val ^ 4 := by
      have hb2 : 1 ≤ b_val ^ 2 := by nlinarith only [hb1']
      have hb3 : 1 ≤ b_val ^ 3 := by nlinarith only [hb1', hb2]
      nlinarith only [hb1', hb3]
    exact le_trans h14 hb4_s₁
  obtain ⟨hDE_ex, hdef_U_loc⟩ :=
    patch_DE_equiv_and_deformation_bound dev hΛ ha_pos W h𝒟_open hpos_cd hfr_cd
      hZ_ode hZ_orth hcov_orth_U hvar_orth_U hvar_decomp
      hp_s₁ hq_s₁_cone hb1_s₁ hJ_unit hJinv_vec hJinv_frob hK_frob_s₁
  exact ⟨hs₁_lt, hq0_ge_a s₁ ⟨hs₁, le_rfl⟩, hq_s₁_cone.2.1, hb1_s₁, hb_s₁_le,
    hsync_bounds, hsync_posDef, hJ_unit, hJ_frob_s₁, hJinv_frob, hK_frob_s₁,
    hDE_ex, hdef_U_loc⟩

end TruthMines.VacuumShrinkingEndContinuation
end
