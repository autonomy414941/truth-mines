module

public import TruthMines.Results.StrongCosmicCensorship.BoostBivectorAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Shifted-Collar Curvature Integration by Parts and `L^p(0, τ₀)` Regularity

Analytical core of the non-pp-wave curvature-blow-up obstruction to `C⁰ ∩ W^{1,p}_{loc}`
(`2 ≤ p < ∞`) Lorentzian extensions:

1. Measure-preserving time-spatial splitting `joinTimeSpatialEquiv4 : ℝ × Vec3 ≃ᵐ Vec4` and
   Lipschitz graph shear `graphShearEquiv4 f : ℝ × Vec3 ≃ᵐ Vec4`, `(s, y') ↦ (f(y') - s, y')`.
2. Almost-everywhere agreement `weakDeriv_ae_eq_pderiv4_on_open` between distributional
   `W^{1,p}_{loc}` weak chart derivatives `D σ μ ν` and classical partial derivatives
   `pderiv4 σ (g_chart · μ ν)` on smooth open under-graph collars `U_<`.
3. Shifted-slice spatial and time integration by parts (`shifted_slice_pderiv4_ibp`) under a
   Lipschitz boundary graph `y₀ = f(y')` via Rademacher's theorem (`LipschitzWith.ae_differentiableAt`
   and `LipschitzWith.integral_lineDeriv_mul_eq`).
4. `shiftedCurvatureIntegral4_memLp`: whenever `2 ≤ p < ∞` with Hölder conjugate `q`, `f` is
   Lipschitz, `χ` is smooth and compactly supported in `ball 0 r`, `g_chart` is `C^∞` on the open
   depth-`2τ₀` collar `U_<` with uniformly bounded metric components (`|g_chart y μ ν| ≤ Cg`),
   uniformly bounded inverse-metric components (`|(g_chart y)⁻¹ μ ν| ≤ 2`), nonvanishing determinant
   (`(g_chart y).det ≠ 0`), and distributional `L^p` weak derivatives on the compact collar
   `K_collar ⊆ c_target`, and the test tensor `T_test` is `C¹` and uniformly bounded (`|T_test| ≤ CT`)
   on `U_<` with conjugate-exponent derivatives `pderiv4 e T_test ∈ L^q(U_<)`, the shifted-graph
   curvature integral `τ ↦ shiftedCurvatureIntegral4 g_chart T_test f χ τ₀ τ` lies in `L^p(0, τ₀)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Time-Spatial Splitting, Graph Shear Equivalence, and Under-Graph Collars -/

/-- Spatial projection `(y₀, y₁, y₂, y₃) ↦ (y₁, y₂, y₃)` from `Vec4` onto `Vec3`. -/
def spatialProj4 (y : Vec4) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

/-- Standard unit coordinate vector `e_i ∈ Vec3`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

@[simp] lemma spatialProj4_apply (y : Vec4) (i : Fin 3) :
    spatialProj4 y i = y i.succ := rfl

@[simp] lemma joinTimeSpatial4_zero (y₀ : ℝ) (y' : Vec3) :
    joinTimeSpatial4 y₀ y' 0 = y₀ := by
  simp [joinTimeSpatial4, mkVec4]

@[simp] lemma joinTimeSpatial4_succ (y₀ : ℝ) (y' : Vec3) (i : Fin 3) :
    joinTimeSpatial4 y₀ y' i.succ = y' i := by
  fin_cases i <;> rfl

@[simp] lemma spatialProj4_joinTimeSpatial4 (y₀ : ℝ) (y' : Vec3) :
    spatialProj4 (joinTimeSpatial4 y₀ y') = y' := by
  ext i
  exact joinTimeSpatial4_succ y₀ y' i

@[simp] lemma joinTimeSpatial4_spatialProj4 (y : Vec4) :
    joinTimeSpatial4 (y 0) (spatialProj4 y) = y := by
  ext a
  fin_cases a <;> rfl

lemma continuous_spatialProj4 : Continuous spatialProj4 := by
  unfold spatialProj4
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i : Fin 3 => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ)

lemma continuous_joinTimeSpatial4 :
    Continuous (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) := by
  unfold joinTimeSpatial4 mkVec4
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a : Fin 4 => ?_)
  fin_cases a
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd

lemma joinTimeSpatial4_add_time (y₀ t : ℝ) (y' : Vec3) :
    joinTimeSpatial4 (y₀ + t) y' = joinTimeSpatial4 y₀ y' + t • basisVec4 0 := by
  ext a
  fin_cases a <;> simp [joinTimeSpatial4, mkVec4, basisVec4_apply]

lemma joinTimeSpatial4_add_spatial (y₀ t : ℝ) (y' : Vec3) (i : Fin 3) :
    joinTimeSpatial4 y₀ (y' + t • basisVec3 i) =
      joinTimeSpatial4 y₀ y' + t • basisVec4 i.succ := by
  ext a
  fin_cases i <;> fin_cases a <;>
    simp [joinTimeSpatial4, mkVec4, basisVec3, basisVec4_apply]

/-- Continuous linear equivalence `(y₀, y') ↦ joinTimeSpatial4 y₀ y'` between `ℝ × Vec3` and `Vec4`. -/
def joinTimeSpatialCLE4 : (ℝ × Vec3) ≃L[ℝ] Vec4 where
  toFun p := joinTimeSpatial4 p.1 p.2
  map_add' p q := by
    ext a
    fin_cases a <;> simp [joinTimeSpatial4, mkVec4]
  map_smul' c p := by
    ext a
    fin_cases a <;> simp [joinTimeSpatial4, mkVec4]
  invFun y := (y 0, spatialProj4 y)
  left_inv p := by
    ext
    · exact joinTimeSpatial4_zero p.1 p.2
    · simp
  right_inv y := joinTimeSpatial4_spatialProj4 y
  continuous_toFun := continuous_joinTimeSpatial4
  continuous_invFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).prodMk continuous_spatialProj4

/-- Measurable equivalence `(y₀, y') ↦ joinTimeSpatial4 y₀ y'` between `ℝ × Vec3` and `Vec4`. -/
def joinTimeSpatialEquiv4 : (ℝ × Vec3) ≃ᵐ Vec4 :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)))

@[simp] lemma joinTimeSpatialEquiv4_apply (p : ℝ × Vec3) :
    joinTimeSpatialEquiv4 p = joinTimeSpatial4 p.1 p.2 := by
  ext a
  fin_cases a <;> rfl

lemma measurePreserving_joinTimeSpatialEquiv4 :
    MeasurePreserving joinTimeSpatialEquiv4 volume volume := by
  unfold joinTimeSpatialEquiv4
  refine ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))).trans ?_
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.trans
    (PiLp.volume_preserving_toLp (Fin 4))

/-- Involution `(s, y') ↦ (f(y') - s, y')` on `ℝ × Vec3` for a measurable graph `f`. -/
def shearProdEquiv (f : Vec3 → ℝ) (hf : Measurable f) : (ℝ × Vec3) ≃ᵐ (ℝ × Vec3) where
  toFun p := (f p.2 - p.1, p.2)
  invFun p := (f p.2 - p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := ((hf.comp measurable_snd).sub measurable_fst).prodMk measurable_snd
  measurable_invFun := ((hf.comp measurable_snd).sub measurable_fst).prodMk measurable_snd

lemma measurePreserving_shearProdEquiv (f : Vec3 → ℝ) (hf : Measurable f) :
    MeasurePreserving (shearProdEquiv f hf) volume volume := by
  let e := shearProdEquiv f hf
  refine ⟨e.measurable, ?_⟩
  ext s hs
  change Measure.map e ((volume : Measure ℝ).prod (volume : Measure Vec3)) s =
    ((volume : Measure ℝ).prod (volume : Measure Vec3)) s
  rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm (e.measurable hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun y' => ?_
  have hpre : ((fun t : ℝ => (t, y')) ⁻¹' (e ⁻¹' s)) =
      (fun t : ℝ => f y' - t) ⁻¹' ((fun t : ℝ => (t, y')) ⁻¹' s) := by
    ext t; rfl
  have hms : MeasurableSet ((fun t : ℝ => (t, y')) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  have hmp : MeasurePreserving (fun t : ℝ => f y' - t) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (f y')
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet]

/-- Shifted-graph measurable equivalence `(s, y') ↦ joinTimeSpatial4 (f y' - s) y'`. -/
def graphShearEquiv4 (f : Vec3 → ℝ) (hf : Measurable f) : (ℝ × Vec3) ≃ᵐ Vec4 :=
  (shearProdEquiv f hf).trans joinTimeSpatialEquiv4

@[simp] lemma graphShearEquiv4_apply (f : Vec3 → ℝ) (hf : Measurable f) (p : ℝ × Vec3) :
    graphShearEquiv4 f hf p = joinTimeSpatial4 (f p.2 - p.1) p.2 := by
  simp [graphShearEquiv4, shearProdEquiv]

lemma measurePreserving_graphShearEquiv4 (f : Vec3 → ℝ) (hf : Measurable f) :
    MeasurePreserving (graphShearEquiv4 f hf) volume volume :=
  (measurePreserving_shearProdEquiv f hf).trans measurePreserving_joinTimeSpatialEquiv4

/-- Open under-graph collar `{y ∈ ℝ⁴ | dist y' 0 < r ∧ f(y') - d < y₀ < f(y')}`. -/
def underGraphCollar4 (f : Vec3 → ℝ) (r d : ℝ) : Set Vec4 :=
  {y : Vec4 | dist (spatialProj4 y) 0 < r ∧ f (spatialProj4 y) - d < y 0 ∧ y 0 < f (spatialProj4 y)}

/-- Compact under-graph collar `{y ∈ ℝ⁴ | y' ∈ closedBall 0 r ∧ f(y') - d ≤ y₀ ≤ f(y')}`. -/
def closedUnderGraphCollar4 (f : Vec3 → ℝ) (r d : ℝ) : Set Vec4 :=
  {y : Vec4 | spatialProj4 y ∈ Metric.closedBall 0 r ∧
    f (spatialProj4 y) - d ≤ y 0 ∧ y 0 ≤ f (spatialProj4 y)}

lemma isOpen_underGraphCollar4 {f : Vec3 → ℝ} (hf : Continuous f) (r d : ℝ) :
    IsOpen (underGraphCollar4 f r d) := by
  have c0 : Continuous (fun y : Vec4 => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
  have cf : Continuous (fun y : Vec4 => f (spatialProj4 y)) := hf.comp continuous_spatialProj4
  exact (isOpen_lt (continuous_spatialProj4.dist continuous_const) continuous_const).inter
    ((isOpen_lt (cf.sub continuous_const) c0).inter (isOpen_lt c0 cf))

lemma isCompact_closedUnderGraphCollar4 {f : Vec3 → ℝ} (hf : Continuous f) (r d : ℝ) :
    IsCompact (closedUnderGraphCollar4 f r d) := by
  have c0 : Continuous (fun y : Vec4 => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
  have cf : Continuous (fun y : Vec4 => f (spatialProj4 y)) := hf.comp continuous_spatialProj4
  have hclosed : IsClosed (closedUnderGraphCollar4 f r d) :=
    (Metric.isClosed_closedBall.preimage continuous_spatialProj4).inter
      ((isClosed_le (cf.sub continuous_const) c0).inter (isClosed_le c0 cf))
  have hB : IsCompact (Metric.closedBall (0 : Vec3) (max r 0)) := isCompact_closedBall 0 _
  obtain ⟨Mf, hMf⟩ := hB.exists_bound_of_continuousOn hf.continuousOn
  let R := max r 0 + Mf + |d| + 1
  refine (isCompact_closedBall (0 : Vec4) R).of_isClosed_subset hclosed fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy' : ‖spatialProj4 y‖ ≤ max r 0 := by
    have : dist (spatialProj4 y) 0 ≤ r := hy.1
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left r 0)
  have hf_bound : |f (spatialProj4 y)| ≤ Mf := by
    have hmem : spatialProj4 y ∈ Metric.closedBall (0 : Vec3) (max r 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy'
    simpa [Real.norm_eq_abs] using hMf (spatialProj4 y) hmem
  have hy0_abs : |y 0| ≤ Mf + |d| := by
    rw [abs_le]
    have h1 := (abs_le.mp hf_bound).1
    have h2 := (abs_le.mp hf_bound).2
    have hd1 : -|d| ≤ d := neg_abs_le d
    have hd2 : d ≤ |d| := le_abs_self d
    constructor <;> linarith [hy.2.1, hy.2.2]
  have hnorm_sq : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖spatialProj4 y‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    ring
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ max r 0 := le_max_right r 0
    have : 0 ≤ Mf := le_trans (abs_nonneg _) hf_bound
    have : 0 ≤ |d| := abs_nonneg d
    dsimp [R]; linarith
  have hnorm_le : ‖y‖ ^ 2 ≤ R ^ 2 := by
    have h0_sq : (y 0) ^ 2 ≤ (Mf + |d|) ^ 2 := by
      rw [← sq_abs (y 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy0_abs 2
    have hs_sq : ‖spatialProj4 y‖ ^ 2 ≤ (max r 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy' 2
    have hMf_nn : 0 ≤ Mf + |d| := le_trans (abs_nonneg _) hy0_abs
    have hr_nn : 0 ≤ max r 0 := le_max_right r 0
    dsimp [R]
    nlinarith [hnorm_sq, h0_sq, hs_sq]
  exact nonneg_le_nonneg_of_sq_le_sq hR_nn (by linarith)

lemma underGraphCollar4_subset_closed (f : Vec3 → ℝ) (r d : ℝ) :
    underGraphCollar4 f r d ⊆ closedUnderGraphCollar4 f r d := by
  intro y hy
  exact ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩

lemma memLp_comp_graphShearEquiv4 {f : Vec3 → ℝ} (hf : Measurable f)
    {G : Vec4 → ℝ} {q : ℝ≥0∞} {K : Set Vec4} {S : Set (ℝ × Vec3)}
    (hS : MeasurableSet S) (_hK : MeasurableSet K)
    (hsub : graphShearEquiv4 f hf '' S ⊆ K)
    (hG : MemLp G q (volume.restrict K)) :
    MemLp (G ∘ graphShearEquiv4 f hf) q (volume.restrict S) := by
  let e := graphShearEquiv4 f hf
  have hmp : MeasurePreserving e volume volume := measurePreserving_graphShearEquiv4 f hf
  have hG_img : MemLp G q (volume.restrict (e '' S)) :=
    hG.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmap_res : Measure.map e (volume.restrict S) = volume.restrict (e '' S) := by
    ext A hA
    rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA),
      Measure.restrict_apply hA]
    have hpre : e ⁻¹' A ∩ S = e ⁻¹' (A ∩ e '' S) := by
      ext p
      simp
    rw [hpre, hmp.measure_preimage (hA.inter (e.measurableEmbedding.measurableSet_image.mpr hS)).nullMeasurableSet]
  rw [← hmap_res] at hG_img
  exact (e.memLp_map_measure_iff).mp hG_img

/-! ### 2. Weak `W^{1,p}_{loc}` Derivatives Equal Classical `pderiv4` on Smooth Open Sets -/

/-- Any locally Lipschitz scalar function with compact support on a proper normed space is globally
Lipschitz. -/
lemma exists_lipschitzWith_of_locallyLipschitz_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {Φ : E → ℝ}
    (hloc : LocallyLipschitz Φ) (hsupp : HasCompactSupport Φ) :
    ∃ K : ℝ≥0, LipschitzWith K Φ := by
  let S := Metric.cthickening 2 (tsupport Φ)
  have hS_comp : IsCompact S := IsCompact.cthickening hsupp
  obtain ⟨K₁, hK₁⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS_comp hloc.locallyLipschitzOn
  obtain ⟨M₀, hM₀⟩ := (show IsCompact (tsupport Φ) from hsupp).exists_bound_of_continuousOn
    hloc.continuous.continuousOn
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right M₀ 0⟩
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := M.2
  have hK₁_nn : (0 : ℝ) ≤ (K₁ : ℝ) := K₁.2
  have hbound : ∀ x : E, ‖Φ x‖ ≤ (M : ℝ) := by
    intro x
    by_cases hx : x ∈ tsupport Φ
    · exact le_trans (hM₀ x hx) (le_max_left M₀ 0)
    · have h0 : Φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, norm_zero]
      exact hM_nn
  refine ⟨K₁ + M, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  push_cast
  by_cases hxyS : x ∈ S ∧ y ∈ S
  · exact le_trans (hK₁.dist_le_mul x hxyS.1 y hxyS.2)
      (mul_le_mul_of_nonneg_right (by linarith only [hM_nn]) dist_nonneg)
  · by_cases hsupp_xy : x ∉ tsupport Φ ∧ y ∉ tsupport Φ
    · rw [image_eq_zero_of_notMem_tsupport hsupp_xy.1,
        image_eq_zero_of_notMem_tsupport hsupp_xy.2, dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    · have hor : x ∈ tsupport Φ ∨ y ∈ tsupport Φ := by
        by_contra hnone
        exact hsupp_xy ⟨fun hx => hnone (Or.inl hx), fun hy => hnone (Or.inr hy)⟩
      rcases hor with hx_ts | hy_ts
      · have hxS : x ∈ S := Metric.self_subset_cthickening _ hx_ts
        have hy_notS : y ∉ S := fun hyS => hxyS ⟨hxS, hyS⟩
        have hy_not_ts : y ∉ tsupport Φ :=
          fun hy_ts => hy_notS (Metric.self_subset_cthickening _ hy_ts)
        have hdist1 : (1 : ℝ) ≤ dist x y := by
          by_contra hlt
          apply hy_notS
          rw [dist_comm] at hlt
          exact Metric.mem_cthickening_of_dist_le y x 2 (tsupport Φ) hx_ts (by linarith)
        rw [image_eq_zero_of_notMem_tsupport hy_not_ts, dist_zero_right]
        calc ‖Φ x‖ ≤ (M : ℝ) := hbound x
          _ = (M : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((K₁ : ℝ) + (M : ℝ)) * dist x y :=
              mul_le_mul (by linarith only [hK₁_nn]) hdist1 zero_le_one (by positivity)
      · have hyS : y ∈ S := Metric.self_subset_cthickening _ hy_ts
        have hx_notS : x ∉ S := fun hxS => hxyS ⟨hxS, hyS⟩
        have hx_not_ts : x ∉ tsupport Φ :=
          fun hx_ts => hx_notS (Metric.self_subset_cthickening _ hx_ts)
        have hdist1 : (1 : ℝ) ≤ dist x y := by
          by_contra hlt
          exact hx_notS (Metric.mem_cthickening_of_dist_le x y 2 (tsupport Φ) hy_ts (by linarith))
        rw [image_eq_zero_of_notMem_tsupport hx_not_ts, dist_zero_left]
        calc ‖Φ y‖ ≤ (M : ℝ) := hbound y
          _ = (M : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((K₁ : ℝ) + (M : ℝ)) * dist x y :=
              mul_le_mul (by linarith only [hK₁_nn]) hdist1 zero_le_one (by positivity)

lemma contDiffOn_locallyLipschitzOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    LocallyLipschitzOn U H := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hloc : LocallyLipschitzOn (Metric.ball x ε) H :=
    (hH.mono hball).locallyLipschitzOn (convex_ball x ε)
  obtain ⟨K, t, ht, hKt⟩ := hloc (Metric.mem_ball_self hε)
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))] at ht
  exact ⟨K, t, nhdsWithin_le_nhds ht, hKt⟩

private lemma integrable_mul_of_hasCompactSupport_continuousOn
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {ψ Φ : E → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U)
    (hΦ_cont : ContinuousOn Φ U) :
    Integrable (fun x => ψ x * Φ x) μ := by
  have hcont : Continuous (fun x => ψ x * Φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hψ_cont.continuousAt.mul (hΦ_cont.continuousAt (hU.mem_nhds hx))
    · have hx_not : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
      have hev : (fun z => ψ z * Φ z) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport ψ)).mem_nhds hx_not] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr hev.symm
  have hsupp : HasCompactSupport (fun x => ψ x * Φ x) := hψ_supp.mul_right
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- On any open set `U ⊆ c.target` where `F` is `C¹`, any distributional weak partial derivative
`D_σ` satisfying `∫ F * pderiv4 σ φ = -∫ D_σ * φ` for all `φ ∈ C^∞_c(c.target)` agrees almost
everywhere on `U` with `pderiv4 σ F`. -/
theorem weakDeriv_ae_eq_pderiv4_on_open
    {F D_σ : Vec4 → ℝ} {c_target U : Set Vec4} (σ : Fin 4)
    (hU_open : IsOpen U) (hU_sub : U ⊆ c_target)
    (hF_c1 : ContDiffOn ℝ 1 F U)
    (hD_loc : ∀ K : Set Vec4, IsCompact K → K ⊆ U → IntegrableOn D_σ K volume)
    (hweak : ∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ c_target →
      (∫ y : Vec4, F y * pderiv4 σ φ y) = -(∫ y : Vec4, D_σ y * φ y)) :
    ∀ᵐ y : Vec4 ∂volume, y ∈ U → D_σ y = pderiv4 σ F y := by
  have hpF_cont : ContinuousOn (pderiv4 σ F) U := by
    intro y hy
    have hFy : ContDiffAt ℝ 1 F y := hF_c1.contDiffAt (hU_open.mem_nhds hy)
    exact (contDiffAt_pderiv4 (n := 0) σ hFy (by simp)).continuousAt.continuousWithinAt
  have hloc_diff : LocallyIntegrableOn (fun y => D_σ y - pderiv4 σ F y) U volume := by
    rw [locallyIntegrableOn_iff hU_open.isLocallyClosed]
    intro K hKU hK_comp
    exact (hD_loc K hK_comp hKU).sub (hpF_cont.mono hKU |>.integrableOn_compact hK_comp)
  have hae0 := hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff
    (fun φ hφ_smooth hφ_supp hφ_sub => by
      let G : Vec4 → ℝ := U.indicator fun y => F y * φ y
      have hG_c1 : ContDiff ℝ 1 G := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ U
        · have hev : G =ᶠ[nhds y] fun z => F z * φ z := by
            filter_upwards [hU_open.mem_nhds hy] with z hz
            exact Set.indicator_of_mem hz _
          exact ((hF_c1.contDiffAt (hU_open.mem_nhds hy)).mul
            (hφ_smooth.contDiffAt.of_le (by simp))).congr_of_eventuallyEq hev
        · have hy_not_ts : y ∉ tsupport φ := fun hts => hy (hφ_sub hts)
          have hev : G =ᶠ[nhds y] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport φ) |>.mem_nhds hy_not_ts]
              with z hz
            have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
            by_cases hzU : z ∈ U
            · simp [G, Set.indicator_of_mem hzU, hz0]
            · simp [G, Set.indicator_of_notMem hzU]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hG_supp : HasCompactSupport G := by
        refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
        rw [Function.mem_support] at hy
        by_contra hnot
        have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
        by_cases hyU : y ∈ U
        · simp [G, Set.indicator_of_mem hyU, h0] at hy
        · simp [G, Set.indicator_of_notMem hyU] at hy
      obtain ⟨KG, hG_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hG_supp hG_c1 one_ne_zero
      have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure Vec4))
        (LipschitzWith.const (1 : ℝ)) hG_lip hG_supp (-basisVec4 σ)
      have hlhs0 : ∫ x : Vec4, lineDeriv ℝ (fun _ : Vec4 => (1 : ℝ)) x (-basisVec4 σ) * G x = 0 := by
        have h0 : ∀ x : Vec4, lineDeriv ℝ (fun _ : Vec4 => (1 : ℝ)) x (-basisVec4 σ) = 0 :=
          fun x => (differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv.trans (by simp)
        simp [h0]
      rw [hlhs0, neg_neg] at hibp
      have hline_G : ∀ x : Vec4,
          lineDeriv ℝ G x (basisVec4 σ) * (1 : ℝ) =
            pderiv4 σ F x * φ x + F x * pderiv4 σ φ x := by
        intro x
        rw [mul_one, (hG_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
        change pderiv4 σ G x = _
        by_cases hxU : x ∈ U
        · have hev : G =ᶠ[nhds x] fun z => F z * φ z := by
            filter_upwards [hU_open.mem_nhds hxU] with z hz
            exact Set.indicator_of_mem hz _
          rw [pderiv4_eq_of_eventuallyEq hev σ,
            pderiv4_mul ((hF_c1.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt one_ne_zero)
              (hφ_smooth.differentiable (by simp) x) σ]
        · have hx_not_ts : x ∉ tsupport φ := fun hts => hxU (hφ_sub hts)
          have hopen_c : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
          have hevG : G =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hx_not_ts] with z hz
            have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
            by_cases hzU : z ∈ U
            · simp [G, Set.indicator_of_mem hzU, hz0]
            · simp [G, Set.indicator_of_notMem hzU]
          have hevφ : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hx_not_ts] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          rw [pderiv4_eq_of_eventuallyEq hevG σ, pderiv4_eq_of_eventuallyEq hevφ σ,
            pderiv4_const, image_eq_zero_of_notMem_tsupport hx_not_ts]
          ring
      simp_rw [hline_G] at hibp
      have hint_pF : Integrable (fun x : Vec4 => pderiv4 σ F x * φ x) volume := by
        simpa only [mul_comm] using
          integrable_mul_of_hasCompactSupport_continuousOn hU_open
            hφ_smooth.continuous hφ_supp hφ_sub hpF_cont
      have hint_Fpφ : Integrable (fun x : Vec4 => F x * pderiv4 σ φ x) volume := by
        have hpφ_cont : Continuous (pderiv4 σ φ) :=
          ((hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
        have hpφ_sub : tsupport (pderiv4 σ φ) ⊆ tsupport φ := by
          refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
          exact closure_mono fun w hw => by
            rw [Function.mem_support] at hw ⊢
            intro hfd0; apply hw; unfold pderiv4; rw [hfd0]; simp
        have hpφ_supp : HasCompactSupport (pderiv4 σ φ) :=
          hφ_supp.of_isClosed_subset (isClosed_tsupport _) hpφ_sub
        simpa only [mul_comm] using
          integrable_mul_of_hasCompactSupport_continuousOn hU_open
            hpφ_cont hpφ_supp (hpφ_sub.trans hφ_sub) hF_c1.continuousOn
      have hsplit : (∫ x : Vec4, pderiv4 σ F x * φ x) + (∫ x : Vec4, F x * pderiv4 σ φ x) = 0 := by
        rw [← integral_add hint_pF hint_Fpφ, ← hibp]
      have hw := hweak φ hφ_smooth hφ_supp (hφ_sub.trans hU_sub)
      have hint_D : Integrable (fun x : Vec4 => D_σ x * φ x) volume := by
        have hDon : IntegrableOn D_σ (tsupport φ) volume := hD_loc (tsupport φ) hφ_supp hφ_sub
        obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuousOn hφ_smooth.continuous.continuousOn
        have hind : Integrable ((tsupport φ).indicator D_σ) volume :=
          (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hDon
        have hm : AEStronglyMeasurable (fun x : Vec4 => D_σ x * φ x) volume := by
          have heq : (fun x : Vec4 => D_σ x * φ x) =
              fun x : Vec4 => (tsupport φ).indicator D_σ x * φ x := by
            ext x
            by_cases hx : x ∈ tsupport φ
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
          rw [heq]
          exact hind.aestronglyMeasurable.mul hφ_smooth.continuous.aestronglyMeasurable
        refine (hind.norm.const_mul (max Mφ 0)).mono' hm (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        by_cases hx : x ∈ tsupport φ
        · rw [Set.indicator_of_mem hx, mul_comm |D_σ x|]
          have hφ_le : |φ x| ≤ max Mφ 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hMφ x hx) (le_max_left Mφ 0)
          exact mul_le_mul_of_nonneg_right hφ_le (abs_nonneg _)
        · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      have hgoal : (∫ x : Vec4, φ x • (D_σ x - pderiv4 σ F x)) =
          (∫ x : Vec4, D_σ x * φ x) - (∫ x : Vec4, pderiv4 σ F x * φ x) := by
        have hpt : (fun x : Vec4 => φ x • (D_σ x - pderiv4 σ F x)) =
            fun x : Vec4 => D_σ x * φ x - pderiv4 σ F x * φ x := by
          ext x; simp [smul_eq_mul]; ring
        rw [hpt, integral_sub hint_D hint_pF]
      rw [hgoal]
      linarith)
  filter_upwards [hae0] with y hy hyU
  linarith [hy hyU]

/-! ### 3. Hölder Integrability and `L^p` Bounds for Christoffel Symbols on Under-Graph Collars -/

/-- Hölder integrability of `u * v` from `MemLp u (ofReal q) μ` and `MemLp v (ofReal p) μ`
for real conjugate exponents `p.HolderConjugate q`, avoiding `HolderTriple` typeclass search. -/
lemma integrable_mul_of_memLp_holderConjugate
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {u v : α → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) μ)
    (hv : MemLp v (ENNReal.ofReal p) μ) :
    Integrable (fun x => u x * v x) μ := by
  refine ⟨hu.aestronglyMeasurable.mul hv.aestronglyMeasurable, ?_⟩
  change (∫⁻ x, ‖u x * v x‖ₑ ∂μ) < ⊤
  have hpt : ∀ x, ‖u x * v x‖ₑ = ‖u x‖ₑ * ‖v x‖ₑ := fun x => by
    simp [enorm_mul]
  simp_rw [hpt]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm
    hu.aestronglyMeasurable.enorm hv.aestronglyMeasurable.enorm
  refine lt_of_le_of_lt hhold (ENNReal.mul_lt_top ?_ ?_)
  · have hq0 : ENNReal.ofReal q ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hpq.symm.pos]
    have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hu.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal (le_of_lt hpq.symm.pos)] at heq
    rw [← heq]
    exact hu.eLpNorm_lt_top
  · have hp0 : ENNReal.ofReal p ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hpq.pos]
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hv.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal (le_of_lt hpq.pos)] at heq
    rw [← heq]
    exact hv.eLpNorm_lt_top

/-- Pointwise Christoffel bound when `|(g y)⁻¹ a b| ≤ 2`. -/
lemma abs_christoffel4_le_sum_pderiv4
    {g : Sym2Field4} {y : Vec4}
    (hinv : ∀ a b : Fin 4, |(g y)⁻¹ a b| ≤ 2)
    (lam b c : Fin 4) :
    |christoffel4 g y lam b c| ≤
      3 * ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 σ (fun z => g z μ ν) y| := by
  set S := ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 σ (fun z => g z μ ν) y|
  unfold christoffel4
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_le :
      |∑ ρ : Fin 4, (g y)⁻¹ lam ρ *
        (pderiv4 b (fun z => g z c ρ) y + pderiv4 c (fun z => g z b ρ) y -
         pderiv4 ρ (fun z => g z b c) y)| ≤ 6 * S := by
    calc |∑ ρ : Fin 4, (g y)⁻¹ lam ρ *
            (pderiv4 b (fun z => g z c ρ) y + pderiv4 c (fun z => g z b ρ) y -
             pderiv4 ρ (fun z => g z b c) y)|
        ≤ ∑ ρ : Fin 4, |(g y)⁻¹ lam ρ *
            (pderiv4 b (fun z => g z c ρ) y + pderiv4 c (fun z => g z b ρ) y -
             pderiv4 ρ (fun z => g z b c) y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : Fin 4, 2 * (|pderiv4 b (fun z => g z c ρ) y| +
            |pderiv4 c (fun z => g z b ρ) y| + |pderiv4 ρ (fun z => g z b c) y|) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          rw [abs_mul]
          refine mul_le_mul (hinv lam ρ) ?_ (abs_nonneg _) (by norm_num)
          have htri1 := abs_sub (pderiv4 b (fun z => g z c ρ) y + pderiv4 c (fun z => g z b ρ) y)
            (pderiv4 ρ (fun z => g z b c) y)
          have htri2 := abs_add_le (pderiv4 b (fun z => g z c ρ) y) (pderiv4 c (fun z => g z b ρ) y)
          linarith
      _ = 2 * ((∑ ρ : Fin 4, |pderiv4 b (fun z => g z c ρ) y|) +
               (∑ ρ : Fin 4, |pderiv4 c (fun z => g z b ρ) y|) +
               (∑ ρ : Fin 4, |pderiv4 ρ (fun z => g z b c) y|)) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (S + S + S) := by
          have s1 : (∑ ρ : Fin 4, |pderiv4 b (fun z => g z c ρ) y|) ≤ S := by
            have ha : (∑ ρ : Fin 4, |pderiv4 b (fun z => g z c ρ) y|) ≤
                ∑ μ : Fin 4, ∑ ρ : Fin 4, |pderiv4 b (fun z => g z μ ρ) y| :=
              Finset.single_le_sum
                (f := fun μ : Fin 4 => ∑ ρ : Fin 4, |pderiv4 b (fun z => g z μ ρ) y|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
            exact ha.trans (Finset.single_le_sum
              (f := fun σ : Fin 4 => ∑ μ : Fin 4, ∑ ρ : Fin 4, |pderiv4 σ (fun z => g z μ ρ) y|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ b))
          have s2 : (∑ ρ : Fin 4, |pderiv4 c (fun z => g z b ρ) y|) ≤ S := by
            have ha : (∑ ρ : Fin 4, |pderiv4 c (fun z => g z b ρ) y|) ≤
                ∑ μ : Fin 4, ∑ ρ : Fin 4, |pderiv4 c (fun z => g z μ ρ) y| :=
              Finset.single_le_sum
                (f := fun μ : Fin 4 => ∑ ρ : Fin 4, |pderiv4 c (fun z => g z μ ρ) y|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
            exact ha.trans (Finset.single_le_sum
              (f := fun σ : Fin 4 => ∑ μ : Fin 4, ∑ ρ : Fin 4, |pderiv4 σ (fun z => g z μ ρ) y|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ c))
          have s3 : (∑ ρ : Fin 4, |pderiv4 ρ (fun z => g z b c) y|) ≤ S := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            have ha : |pderiv4 ρ (fun z => g z b c) y| ≤ ∑ ν : Fin 4, |pderiv4 ρ (fun z => g z b ν) y| :=
              Finset.single_le_sum
                (f := fun ν : Fin 4 => |pderiv4 ρ (fun z => g z b ν) y|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
            exact ha.trans (Finset.single_le_sum
              (f := fun μ : Fin 4 => ∑ ν : Fin 4, |pderiv4 ρ (fun z => g z μ ν) y|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))
          linarith
      _ = 6 * S := by ring
  linarith

/-! ### 4. Unified Shifted-Slice Spatial and Time Integration by Parts -/

/-- Boundary trace normal weight `w_a(y')` on `y₀ = f(y')`: `1` for `a = 0` and
`-fderiv ℝ f y' (basisVec3 i)` for `a = i.succ`. -/
def boundaryNormalWeight4 (f : Vec3 → ℝ) (a : Fin 4) (y' : Vec3) : ℝ :=
  Fin.cases (1 : ℝ) (fun i : Fin 3 => -fderiv ℝ f y' (basisVec3 i)) a

/-- Cutoff derivative bulk weight `η_a(y')`: `0` for `a = 0` and
`-fderiv ℝ χ y' (basisVec3 i)` for `a = i.succ`. -/
def cutoffDerivWeight4 (χ : Vec3 → ℝ) (a : Fin 4) (y' : Vec3) : ℝ :=
  Fin.cases (0 : ℝ) (fun i : Fin 3 => -fderiv ℝ χ y' (basisVec3 i)) a

lemma norm_basisVec3 (i : Fin 3) : ‖basisVec3 i‖ = 1 := by
  rw [basisVec3, EuclideanSpace.norm_eq]
  fin_cases i <;> simp

lemma dist_joinTimeSpatial4_sq (a₁ a₂ : ℝ) (z₁ z₂ : Vec3) :
    dist (joinTimeSpatial4 a₁ z₁) (joinTimeSpatial4 a₂ z₂) ^ 2 =
      (a₁ - a₂) ^ 2 + dist z₁ z₂ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, joinTimeSpatial4, mkVec4]
  ring

lemma abs_boundaryNormalWeight4_le {f : Vec3 → ℝ} {Kf : ℝ≥0}
    (hf : LipschitzWith Kf f) (a : Fin 4) (y' : Vec3) :
    |boundaryNormalWeight4 f a y'| ≤ 1 + (Kf : ℝ) := by
  unfold boundaryNormalWeight4
  refine Fin.cases ?_ (fun i : Fin 3 => ?_) a
  · simp
  · simp only [Fin.cases_succ, abs_neg]
    have hfn : ‖fderiv ℝ f y'‖ ≤ (Kf : ℝ) := norm_fderiv_le_of_lipschitz ℝ hf
    have hle : |fderiv ℝ f y' (basisVec3 i)| ≤ ‖fderiv ℝ f y'‖ * ‖basisVec3 i‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ f y').le_opNorm (basisVec3 i)
    rw [norm_basisVec3, mul_one] at hle
    linarith [hle]

lemma hasDerivAt_shifted_time {H : Vec4 → ℝ} {f : Vec3 → ℝ} {y' : Vec3} {s : ℝ}
    (hH : DifferentiableAt ℝ H (joinTimeSpatial4 (f y' - s) y')) :
    HasDerivAt (fun t : ℝ => H (joinTimeSpatial4 (f y' - t) y'))
      (-pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) s := by
  have hpath : HasDerivAt (fun t : ℝ => joinTimeSpatial4 (f y' - t) y') (-basisVec4 0) s := by
    have heq : (fun t : ℝ => joinTimeSpatial4 (f y' - t) y') =
        fun t : ℝ => joinTimeSpatial4 (f y' - s) y' + (t - s) • (-basisVec4 0) := by
      ext t a
      have hts : f y' - t = (f y' - s) + (s - t) := by ring
      rw [hts, joinTimeSpatial4_add_time]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    rw [heq]
    simpa [one_smul] using
      (((hasDerivAt_id s).sub_const s).smul_const (-basisVec4 0)).const_add
        (joinTimeSpatial4 (f y' - s) y')
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt s hpath
  rw [map_neg] at hcomp
  exact hcomp

lemma hasLineDerivAt_shifted_spatial {H : Vec4 → ℝ} {f : Vec3 → ℝ} {y' : Vec3} {s : ℝ}
    (hf : DifferentiableAt ℝ f y')
    (hH : DifferentiableAt ℝ H (joinTimeSpatial4 (f y' - s) y')) (i : Fin 3) :
    HasLineDerivAt ℝ (fun z' : Vec3 => H (joinTimeSpatial4 (f z' - s) z'))
      (pderiv4 0 H (joinTimeSpatial4 (f y' - s) y') * fderiv ℝ f y' (basisVec3 i) +
       pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y'))
      y' (basisVec3 i) := by
  rw [HasLineDerivAt]
  have hline : HasDerivAt (fun t : ℝ => y' + t • basisVec3 i) (basisVec3 i) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 i)).const_add y'
  have hf_t : HasDerivAt (fun t : ℝ => f (y' + t • basisVec3 i) - s)
      (fderiv ℝ f y' (basisVec3 i)) 0 := by
    have h0 : y' + (0 : ℝ) • basisVec3 i = y' := by simp
    have hf' : HasFDerivAt f (fderiv ℝ f y') (y' + (0 : ℝ) • basisVec3 i) := by
      rw [h0]; exact hf.hasFDerivAt
    exact (hf'.comp_hasDerivAt 0 hline).sub_const s
  have hmap_eq : (fun t : ℝ => joinTimeSpatial4 (f (y' + t • basisVec3 i) - s) (y' + t • basisVec3 i)) =
      fun t : ℝ => joinTimeSpatialCLE4 (f (y' + t • basisVec3 i) - s, y' + t • basisVec3 i) := rfl
  have hpair : HasDerivAt
      (fun t : ℝ => (f (y' + t • basisVec3 i) - s, y' + t • basisVec3 i))
      (fderiv ℝ f y' (basisVec3 i), basisVec3 i) 0 :=
    hf_t.prodMk hline
  have hvec : HasDerivAt
      (fun t : ℝ => joinTimeSpatial4 (f (y' + t • basisVec3 i) - s) (y' + t • basisVec3 i))
      (joinTimeSpatialCLE4 (fderiv ℝ f y' (basisVec3 i), basisVec3 i)) 0 := by
    rw [hmap_eq]
    exact joinTimeSpatialCLE4.hasFDerivAt.comp_hasDerivAt 0 hpair
  have hpt0 : joinTimeSpatial4 (f (y' + (0 : ℝ) • basisVec3 i) - s) (y' + (0 : ℝ) • basisVec3 i) =
      joinTimeSpatial4 (f y' - s) y' := by simp
  have hH' : HasFDerivAt H (fderiv ℝ H (joinTimeSpatial4 (f y' - s) y'))
      (joinTimeSpatial4 (f (y' + (0 : ℝ) • basisVec3 i) - s) (y' + (0 : ℝ) • basisVec3 i)) := by
    rw [hpt0]; exact hH.hasFDerivAt
  have hcomp := hH'.comp_hasDerivAt 0 hvec
  have hcle_val : joinTimeSpatialCLE4 (fderiv ℝ f y' (basisVec3 i), basisVec3 i) =
      (fderiv ℝ f y' (basisVec3 i)) • basisVec4 0 + basisVec4 i.succ := by
    have h1 := joinTimeSpatial4_add_time 0 (fderiv ℝ f y' (basisVec3 i)) (basisVec3 i)
    rw [zero_add] at h1
    have h2 := joinTimeSpatial4_add_spatial 0 1 0 i
    change joinTimeSpatial4 (fderiv ℝ f y' (basisVec3 i)) (basisVec3 i) = _
    rw [h1]
    have h3 : joinTimeSpatial4 0 (basisVec3 i) = basisVec4 i.succ := by
      have := h2
      simp [one_smul] at this
      have h00 : joinTimeSpatial4 0 0 = 0 := by
        ext a; fin_cases a <;> simp [joinTimeSpatial4, mkVec4]
      rw [h00, zero_add] at this
      exact this
    rw [h3, add_comm]
  rw [hcle_val, map_add, map_smul, smul_eq_mul, mul_comm] at hcomp
  exact hcomp

/-- Unified shifted-slice integration by parts for `pderiv4 a H` (`a : Fin 4`) under a Lipschitz
graph `y₀ = f(y')` on `U_col = underGraphCollar4 f r (2 * τ₀)` for any `τ ∈ (0, τ₀)`. -/
theorem shifted_slice_pderiv4_ibp
    {H : Vec4 → ℝ} {f : Vec3 → ℝ} {Kf : ℝ≥0} {χ : Vec3 → ℝ} {r τ₀ τ : ℝ}
    (_hr : 0 < r) (hτ₀ : 0 < τ₀) (hτ : τ ∈ Set.Ioo 0 τ₀)
    (hf : LipschitzWith Kf f)
    (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Metric.ball (0 : Vec3) r)
    (hH : ContDiffOn ℝ 1 H (underGraphCollar4 f r (2 * τ₀)))
    (a : Fin 4) :
    (∫ y' : Vec3, χ y' *
      (∫ s in Set.Ioo τ τ₀, pderiv4 a H (joinTimeSpatial4 (f y' - s) y'))) =
    (∫ y' : Vec3, χ y' * boundaryNormalWeight4 f a y' *
      (H (joinTimeSpatial4 (f y' - τ) y') - H (joinTimeSpatial4 (f y' - τ₀) y'))) +
    (∫ s in Set.Ioo τ τ₀,
      (∫ y' : Vec3, cutoffDerivWeight4 χ a y' * H (joinTimeSpatial4 (f y' - s) y'))) := by
  let U_col := underGraphCollar4 f r (2 * τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 hf.continuous r (2 * τ₀)
  have hmem_U : ∀ y' ∈ Metric.ball (0 : Vec3) r, ∀ s ∈ Set.Icc τ τ₀,
      joinTimeSpatial4 (f y' - s) y' ∈ U_col := by
    intro y' hy' s hs
    refine ⟨?_, ?_, ?_⟩
    · simpa using hy'
    · simp; linarith [hs.1, hs.2, hτ.1, hτ.2, hτ₀]
    · simp; linarith [hs.1, hτ.1]
  have hpH_cont : ∀ b : Fin 4, ContinuousOn (pderiv4 b H) U_col := by
    intro b z hz
    exact (contDiffAt_pderiv4 (n := 0) b (hH.contDiffAt (hU_open.mem_nhds hz)) (by simp))
      |>.continuousAt.continuousWithinAt
  have hftc_time : ∀ y' ∈ Metric.ball (0 : Vec3) r,
      (∫ s in Set.Ioo τ τ₀, pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) =
        H (joinTimeSpatial4 (f y' - τ) y') - H (joinTimeSpatial4 (f y' - τ₀) y') := by
    intro y' hy'
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hτ.2)]
    have hderiv : ∀ s ∈ Set.uIcc τ τ₀,
        HasDerivAt (fun t : ℝ => -H (joinTimeSpatial4 (f y' - t) y'))
          (pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) s := by
      intro s hs
      rw [Set.uIcc_of_le (le_of_lt hτ.2)] at hs
      have hdiff : DifferentiableAt ℝ H (joinTimeSpatial4 (f y' - s) y') :=
        (hH.contDiffAt (hU_open.mem_nhds (hmem_U y' hy' s hs))).differentiableAt one_ne_zero
      simpa using (hasDerivAt_shifted_time hdiff).fun_neg
    have hint : IntervalIntegrable (fun s => pderiv4 0 H (joinTimeSpatial4 (f y' - s) y'))
        volume τ τ₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (le_of_lt hτ.2)]
      refine (hpH_cont 0).comp ?_ fun s hs => hmem_U y' hy' s hs
      exact continuous_joinTimeSpatial4.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        |>.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  refine Fin.cases ?_ (fun i : Fin 3 => ?_) a
  · -- Case a = 0
    simp only [boundaryNormalWeight4, cutoffDerivWeight4, Fin.cases_zero, mul_one, zero_mul,
      integral_zero, add_zero]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only
    by_cases hy' : y' ∈ tsupport χ
    · rw [hftc_time y' (hχ_sub hy')]
    · simp [image_eq_zero_of_notMem_tsupport hy']
  · -- Case a = i.succ
    simp only [boundaryNormalWeight4, cutoffDerivWeight4, Fin.cases_succ]
    -- First prove the slicewise spatial IBP for every s ∈ Icc τ τ₀
    have hslice : ∀ s ∈ Set.Icc τ τ₀,
        (∫ y' : Vec3, χ y' * pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y')) =
          (∫ y' : Vec3, (-fderiv ℝ χ y' (basisVec3 i)) * H (joinTimeSpatial4 (f y' - s) y')) +
          (∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
            pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) := by
      intro s hs
      let Φ_s : Vec3 → ℝ :=
        (Metric.ball (0 : Vec3) r).indicator fun y' =>
          χ y' * H (joinTimeSpatial4 (f y' - s) y')
      have hΦ_supp : HasCompactSupport Φ_s := by
        refine HasCompactSupport.of_support_subset_isCompact hχ_supp fun y' hy' => ?_
        rw [Function.mem_support] at hy'
        by_contra hnot
        have h0 : χ y' = 0 := image_eq_zero_of_notMem_tsupport hnot
        by_cases hb : y' ∈ Metric.ball (0 : Vec3) r
        · simp [Φ_s, Set.indicator_of_mem hb, h0] at hy'
        · simp [Φ_s, Set.indicator_of_notMem hb] at hy'
      have hH_loc : LocallyLipschitzOn U_col H :=
        contDiffOn_locallyLipschitzOn_open hU_open hH
      have hΦ_loc : LocallyLipschitz Φ_s := by
        intro y'
        by_cases hy' : y' ∈ Metric.ball (0 : Vec3) r
        · have hmap_lip : LipschitzWith (Kf + 1) (fun z' : Vec3 => joinTimeSpatial4 (f z' - s) z') := by
            refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
            push_cast
            have hd_sq : dist (joinTimeSpatial4 (f z₁ - s) z₁) (joinTimeSpatial4 (f z₂ - s) z₂) ^ 2 =
                (f z₁ - f z₂) ^ 2 + dist z₁ z₂ ^ 2 := by
              rw [dist_joinTimeSpatial4_sq]
              ring
            have hdf : |f z₁ - f z₂| ≤ (Kf : ℝ) * dist z₁ z₂ := by
              simpa [Real.dist_eq] using hf.dist_le_mul z₁ z₂
            have hdf_sq : (f z₁ - f z₂) ^ 2 ≤ ((Kf : ℝ) * dist z₁ z₂) ^ 2 := by
              rw [← sq_abs (f z₁ - f z₂)]
              exact pow_le_pow_left₀ (abs_nonneg _) hdf 2
            have hrhs_nn : 0 ≤ ((Kf : ℝ) + 1) * dist z₁ z₂ :=
              mul_nonneg (by positivity) dist_nonneg
            refine nonneg_le_nonneg_of_sq_le_sq hrhs_nn ?_
            have hcross : 0 ≤ 2 * (Kf : ℝ) * dist z₁ z₂ ^ 2 := by positivity
            linarith [hd_sq, hdf_sq, hcross, show (((Kf : ℝ) + 1) * dist z₁ z₂) ^ 2 =
              ((Kf : ℝ) * dist z₁ z₂) ^ 2 + dist z₁ z₂ ^ 2 + 2 * (Kf : ℝ) * dist z₁ z₂ ^ 2 by ring]
          obtain ⟨KH, tH, htH, hlipH⟩ := hH_loc (hmem_U y' hy' s hs)
          rw [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds (hmem_U y' hy' s hs))] at htH
          obtain ⟨Kχ, hχ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
            hχ_supp (hχ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) one_ne_zero
          have hpre_nhds : ((fun z' : Vec3 => joinTimeSpatial4 (f z' - s) z') ⁻¹' tH) ∩
              Metric.ball (0 : Vec3) r ∈ nhds y' :=
            Filter.inter_mem (hmap_lip.continuous.continuousAt.preimage_mem_nhds htH)
              (Metric.isOpen_ball.mem_nhds hy')
          obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
          let V := Metric.closedBall y' (ε / 2)
          have hV_comp : IsCompact V := isCompact_closedBall y' (ε / 2)
          have hV_sub : V ⊆ ((fun z' : Vec3 => joinTimeSpatial4 (f z' - s) z') ⁻¹' tH) ∩
              Metric.ball (0 : Vec3) r :=
            (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball_sub
          have hV_nhds : V ∈ nhds y' := Metric.closedBall_mem_nhds y' (half_pos hε)
          have hcomp_lip : LipschitzOnWith (KH * (Kf + 1))
              (fun z' : Vec3 => H (joinTimeSpatial4 (f z' - s) z')) V :=
            hlipH.comp (hmap_lip.lipschitzOnWith) (fun z' hz' => (hV_sub hz').1)
          obtain ⟨M₁, hM₁⟩ := hV_comp.exists_bound_of_continuousOn hχ_smooth.continuous.continuousOn
          obtain ⟨M₂, hM₂⟩ := hV_comp.exists_bound_of_continuousOn hcomp_lip.continuousOn
          let B₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right M₁ 0⟩
          let B₂ : ℝ≥0 := ⟨max M₂ 0, le_max_right M₂ 0⟩
          refine ⟨B₁ * (KH * (Kf + 1)) + B₂ * Kχ, V, hV_nhds, ?_⟩
          refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
          have hz₁_b : z₁ ∈ Metric.ball (0 : Vec3) r := (hV_sub hz₁).2
          have hz₂_b : z₂ ∈ Metric.ball (0 : Vec3) r := (hV_sub hz₂).2
          simp only [Φ_s, Set.indicator_of_mem hz₁_b, Set.indicator_of_mem hz₂_b, Real.dist_eq]
          push_cast
          have hsplit : χ z₁ * H (joinTimeSpatial4 (f z₁ - s) z₁) -
              χ z₂ * H (joinTimeSpatial4 (f z₂ - s) z₂) =
              χ z₁ * (H (joinTimeSpatial4 (f z₁ - s) z₁) - H (joinTimeSpatial4 (f z₂ - s) z₂)) +
              H (joinTimeSpatial4 (f z₂ - s) z₂) * (χ z₁ - χ z₂) := by ring
          rw [hsplit]
          have htri := abs_add_le
            (χ z₁ * (H (joinTimeSpatial4 (f z₁ - s) z₁) - H (joinTimeSpatial4 (f z₂ - s) z₂)))
            (H (joinTimeSpatial4 (f z₂ - s) z₂) * (χ z₁ - χ z₂))
          rw [abs_mul, abs_mul] at htri
          have hb1 : |χ z₁| ≤ (B₁ : ℝ) :=
            le_trans (by simpa [Real.norm_eq_abs] using hM₁ z₁ hz₁) (le_max_left M₁ 0)
          have hb2 : |H (joinTimeSpatial4 (f z₂ - s) z₂)| ≤ (B₂ : ℝ) :=
            le_trans (by simpa [Real.norm_eq_abs] using hM₂ z₂ hz₂) (le_max_left M₂ 0)
          have hl1 : |H (joinTimeSpatial4 (f z₁ - s) z₁) - H (joinTimeSpatial4 (f z₂ - s) z₂)| ≤
              ((KH : ℝ) * ((Kf : ℝ) + 1)) * dist z₁ z₂ := by
            simpa [Real.dist_eq] using hcomp_lip.dist_le_mul z₁ hz₁ z₂ hz₂
          have hl2 : |χ z₁ - χ z₂| ≤ (Kχ : ℝ) * dist z₁ z₂ := by
            simpa [Real.dist_eq] using hχ_lip.dist_le_mul z₁ z₂
          have hm1 := mul_le_mul hb1 hl1 (abs_nonneg _) B₁.2
          have hm2 := mul_le_mul hb2 hl2 (abs_nonneg _) B₂.2
          linarith
        · have hy_not_ts : y' ∉ tsupport χ := fun hts => hy' (hχ_sub hts)
          have hopen_c : IsOpen (tsupport χ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport χ)
          refine ⟨0, (tsupport χ)ᶜ, hopen_c.mem_nhds hy_not_ts, ?_⟩
          refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
          have h0₁ : χ z₁ = 0 := image_eq_zero_of_notMem_tsupport hz₁
          have h0₂ : χ z₂ = 0 := image_eq_zero_of_notMem_tsupport hz₂
          have hv₁ : Φ_s z₁ = 0 := by
            by_cases hb₁ : z₁ ∈ Metric.ball (0 : Vec3) r
            · simp [Φ_s, Set.indicator_of_mem hb₁, h0₁]
            · simp [Φ_s, Set.indicator_of_notMem hb₁]
          have hv₂ : Φ_s z₂ = 0 := by
            by_cases hb₂ : z₂ ∈ Metric.ball (0 : Vec3) r
            · simp [Φ_s, Set.indicator_of_mem hb₂, h0₂]
            · simp [Φ_s, Set.indicator_of_notMem hb₂]
          simp [hv₁, hv₂]
      obtain ⟨KΦ, hΦ_lip⟩ :=
        exists_lipschitzWith_of_locallyLipschitz_of_hasCompactSupport hΦ_loc hΦ_supp
      have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure Vec3))
        (LipschitzWith.const (1 : ℝ)) hΦ_lip hΦ_supp (-basisVec3 i)
      have hlhs0 : ∫ x : Vec3, lineDeriv ℝ (fun _ : Vec3 => (1 : ℝ)) x (-basisVec3 i) * Φ_s x = 0 := by
        have h0 : ∀ x : Vec3, lineDeriv ℝ (fun _ : Vec3 => (1 : ℝ)) x (-basisVec3 i) = 0 :=
          fun x => (differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv.trans (by simp)
        simp [h0]
      rw [hlhs0, neg_neg] at hibp
      have hae_line : ∀ᵐ y' : Vec3 ∂volume,
          lineDeriv ℝ Φ_s y' (basisVec3 i) * (1 : ℝ) =
            (fderiv ℝ χ y' (basisVec3 i) * H (joinTimeSpatial4 (f y' - s) y') +
             χ y' * fderiv ℝ f y' (basisVec3 i) * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) +
            χ y' * pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y') := by
        filter_upwards [hf.ae_differentiableAt] with y' hfy'
        rw [mul_one]
        by_cases hy' : y' ∈ Metric.ball (0 : Vec3) r
        · have hev : Φ_s =ᶠ[nhds y'] fun z' => χ z' * H (joinTimeSpatial4 (f z' - s) z') := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z' hz'
            exact Set.indicator_of_mem hz' _
          have hH_diff : DifferentiableAt ℝ H (joinTimeSpatial4 (f y' - s) y') :=
            (hH.contDiffAt (hU_open.mem_nhds (hmem_U y' hy' s hs))).differentiableAt one_ne_zero
          have hld_H := hasLineDerivAt_shifted_spatial hfy' hH_diff i
          have hld_χ : HasLineDerivAt ℝ χ (fderiv ℝ χ y' (basisVec3 i)) y' (basisVec3 i) :=
            (hχ_smooth.differentiable (by simp) y').hasFDerivAt.hasLineDerivAt (basisVec3 i)
          have hld_mul : HasLineDerivAt ℝ (fun z' => χ z' * H (joinTimeSpatial4 (f z' - s) z'))
              (fderiv ℝ χ y' (basisVec3 i) * H (joinTimeSpatial4 (f y' - s) y') +
               χ y' * (pderiv4 0 H (joinTimeSpatial4 (f y' - s) y') * fderiv ℝ f y' (basisVec3 i) +
                 pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y'))) y' (basisVec3 i) := by
            rw [HasLineDerivAt] at hld_χ hld_H ⊢
            have hm := hld_χ.fun_mul hld_H
            simp only [zero_smul, add_zero] at hm
            convert hm using 1
          have hld_Φ : HasLineDerivAt ℝ Φ_s
              (fderiv ℝ χ y' (basisVec3 i) * H (joinTimeSpatial4 (f y' - s) y') +
               χ y' * (pderiv4 0 H (joinTimeSpatial4 (f y' - s) y') * fderiv ℝ f y' (basisVec3 i) +
                 pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y'))) y' (basisVec3 i) := by
            rw [HasLineDerivAt] at hld_mul ⊢
            refine hld_mul.congr_of_eventuallyEq ?_
            have hline_cont : Continuous (fun t : ℝ => y' + t • basisVec3 i) :=
              continuous_const.add (continuous_id.smul continuous_const)
            have h0 : y' + (0 : ℝ) • basisVec3 i = y' := by simp
            filter_upwards [hline_cont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hev)]
              with t ht
            exact ht
          rw [hld_Φ.lineDeriv]
          ring
        · have hy_not_ts : y' ∉ tsupport χ := fun hts => hy' (hχ_sub hts)
          have hopen_c : IsOpen (tsupport χ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport χ)
          have hev0 : Φ_s =ᶠ[nhds y'] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hy_not_ts] with z' hz'
            have h0 : χ z' = 0 := image_eq_zero_of_notMem_tsupport hz'
            by_cases hb : z' ∈ Metric.ball (0 : Vec3) r
            · simp [Φ_s, Set.indicator_of_mem hb, h0]
            · simp [Φ_s, Set.indicator_of_notMem hb]
          have hevχ : χ =ᶠ[nhds y'] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hy_not_ts] with z' hz'
            exact image_eq_zero_of_notMem_tsupport hz'
          have hld0 : HasLineDerivAt ℝ Φ_s 0 y' (basisVec3 i) := by
            rw [HasLineDerivAt]
            refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
            have hline_cont : Continuous (fun t : ℝ => y' + t • basisVec3 i) :=
              continuous_const.add (continuous_id.smul continuous_const)
            have h0 : y' + (0 : ℝ) • basisVec3 i = y' := by simp
            filter_upwards [hline_cont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hev0)]
              with t ht
            exact ht
          rw [hld0.lineDeriv, hevχ.fderiv_eq]
          simp [image_eq_zero_of_notMem_tsupport hy_not_ts]
      rw [integral_congr_ae hae_line] at hibp
      -- Integrability of the 3 compactly supported terms on Vec3
      have hmap_cont : Continuous (fun z' : Vec3 => joinTimeSpatial4 (f z' - s) z') :=
        continuous_joinTimeSpatial4.comp ((hf.continuous.sub continuous_const).prodMk continuous_id)
      have hint1 : Integrable (fun y' : Vec3 =>
          fderiv ℝ χ y' (basisVec3 i) * H (joinTimeSpatial4 (f y' - s) y')) volume := by
        have hdχ_cont : Continuous (fun y' : Vec3 => fderiv ℝ χ y' (basisVec3 i)) :=
          (hχ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
        have hdχ_sub : tsupport (fun y' : Vec3 => fderiv ℝ χ y' (basisVec3 i)) ⊆ tsupport χ := by
          refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := χ))
          exact closure_mono fun y' hy' => by
            rw [Function.mem_support] at hy' ⊢
            intro h0; apply hy'; rw [h0]; simp
        have hdχ_supp : HasCompactSupport (fun y' : Vec3 => fderiv ℝ χ y' (basisVec3 i)) :=
          hχ_supp.of_isClosed_subset (isClosed_tsupport _) hdχ_sub
        exact integrable_mul_of_hasCompactSupport_continuousOn Metric.isOpen_ball
          hdχ_cont hdχ_supp (hdχ_sub.trans hχ_sub)
          (hH.continuousOn.comp hmap_cont.continuousOn fun y' hy' => hmem_U y' hy' s hs)
      have hint2 : Integrable (fun y' : Vec3 =>
          χ y' * fderiv ℝ f y' (basisVec3 i) * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y'))
          volume := by
        have hbase : Integrable (fun y' : Vec3 =>
            χ y' * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) volume :=
          integrable_mul_of_hasCompactSupport_continuousOn Metric.isOpen_ball
            hχ_smooth.continuous hχ_supp hχ_sub
            ((hpH_cont 0).comp hmap_cont.continuousOn fun y' hy' => hmem_U y' hy' s hs)
        have hdf_meas : AEStronglyMeasurable (fun y' : Vec3 => fderiv ℝ f y' (basisVec3 i)) volume := by
          have hld_meas : AEStronglyMeasurable (fun y' : Vec3 => lineDeriv ℝ f y' (basisVec3 i)) volume :=
            aestronglyMeasurable_lineDeriv (𝕜 := ℝ) (v := basisVec3 i) hf.continuous volume
          refine hld_meas.congr ?_
          filter_upwards [hf.ae_differentiableAt] with y' hy'
          exact hy'.lineDeriv_eq_fderiv
        have hmeas2 : AEStronglyMeasurable (fun y' : Vec3 =>
            χ y' * fderiv ℝ f y' (basisVec3 i) * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y'))
            volume := by
          have hrew : (fun y' : Vec3 =>
              χ y' * fderiv ℝ f y' (basisVec3 i) * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) =
              fun y' : Vec3 => (χ y' * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) *
                fderiv ℝ f y' (basisVec3 i) := by ext y'; ring
          rw [hrew]
          exact hbase.aestronglyMeasurable.mul hdf_meas
        refine (hbase.norm.const_mul (Kf : ℝ)).mono' hmeas2 (Eventually.of_forall fun y' => ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        have hdf_le : |fderiv ℝ f y' (basisVec3 i)| ≤ (Kf : ℝ) := by
          have h1 : ‖fderiv ℝ f y'‖ ≤ (Kf : ℝ) := norm_fderiv_le_of_lipschitz ℝ hf
          have h2 : |fderiv ℝ f y' (basisVec3 i)| ≤ ‖fderiv ℝ f y'‖ * ‖basisVec3 i‖ := by
            simpa [Real.norm_eq_abs] using (fderiv ℝ f y').le_opNorm (basisVec3 i)
          rw [norm_basisVec3, mul_one] at h2
          exact h2.trans h1
        calc |χ y'| * |fderiv ℝ f y' (basisVec3 i)| * |pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')|
            = |fderiv ℝ f y' (basisVec3 i)| * (|χ y'| * |pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')|) := by ring
          _ ≤ (Kf : ℝ) * (|χ y'| * |pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')|) :=
              mul_le_mul_of_nonneg_right hdf_le (by positivity)
      have hint3 : Integrable (fun y' : Vec3 =>
          χ y' * pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y')) volume :=
        integrable_mul_of_hasCompactSupport_continuousOn Metric.isOpen_ball
          hχ_smooth.continuous hχ_supp hχ_sub
          ((hpH_cont i.succ).comp hmap_cont.continuousOn fun y' hy' => hmem_U y' hy' s hs)
      have hint12 : Integrable (fun y' : Vec3 =>
          fderiv ℝ χ y' (basisVec3 i) * H (joinTimeSpatial4 (f y' - s) y') +
          χ y' * fderiv ℝ f y' (basisVec3 i) * pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) volume :=
        hint1.add hint2
      rw [integral_add hint12 hint3, integral_add hint1 hint2] at hibp
      have hneg1 : (∫ y' : Vec3, (-fderiv ℝ χ y' (basisVec3 i)) * H (joinTimeSpatial4 (f y' - s) y')) =
          -(∫ y' : Vec3, fderiv ℝ χ y' (basisVec3 i) * H (joinTimeSpatial4 (f y' - s) y')) := by
        simp_rw [neg_mul, integral_neg]
      have hneg2 : (∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
            pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) =
          -(∫ y' : Vec3, χ y' * fderiv ℝ f y' (basisVec3 i) *
            pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) := by
        have hpt : (fun y' : Vec3 => χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
              pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) =
            fun y' : Vec3 => -(χ y' * fderiv ℝ f y' (basisVec3 i) *
              pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')) := by ext y'; ring
        rw [hpt, integral_neg]
      rw [hneg1, hneg2]
      linarith
    -- Product integrability on Ioo τ τ₀ × Vec3 for Fubini swap
    let μ_s : Measure ℝ := volume.restrict (Set.Ioo τ τ₀)
    have hK_rect : IsCompact (Set.Icc τ τ₀ ×ˢ tsupport χ) := isCompact_Icc.prod hχ_supp
    have hshear_cont : Continuous (fun p : ℝ × Vec3 => joinTimeSpatial4 (f p.2 - p.1) p.2) :=
      continuous_joinTimeSpatial4.comp
        (((hf.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)
    have hprod_int_aux : ∀ (w : Vec3 → ℝ) (Φ : Vec4 → ℝ),
        AEStronglyMeasurable w volume →
        (∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ y', |w y'| ≤ Cw ∧ (y' ∉ tsupport χ → w y' = 0)) →
        ContinuousOn Φ U_col →
        Integrable (fun p : ℝ × Vec3 => w p.2 * Φ (joinTimeSpatial4 (f p.2 - p.1) p.2))
          (μ_s.prod (volume : Measure Vec3)) := by
      intro w Φ hw_meas ⟨Cw, hCw_nn, hw_bd⟩ hΦ_cont
      let S_open : Set (ℝ × Vec3) := Set.Ioo τ τ₀ ×ˢ Metric.ball (0 : Vec3) r
      have hS_meas : MeasurableSet S_open := (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
      have hΦ_S : ContinuousOn (fun p : ℝ × Vec3 => Φ (joinTimeSpatial4 (f p.2 - p.1) p.2)) S_open :=
        hΦ_cont.comp hshear_cont.continuousOn fun p hp =>
          hmem_U p.2 hp.2 p.1 ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩
      have hΦ_ind_meas : AEStronglyMeasurable
          (S_open.indicator fun p : ℝ × Vec3 => Φ (joinTimeSpatial4 (f p.2 - p.1) p.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        rw [aestronglyMeasurable_indicator_iff hS_meas]
        exact hΦ_S.aestronglyMeasurable hS_meas
      have hw_prod_meas : AEStronglyMeasurable (fun p : ℝ × Vec3 => w p.2)
          (μ_s.prod (volume : Measure Vec3)) :=
        hw_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hmeas_prod : AEStronglyMeasurable
          (fun p : ℝ × Vec3 => w p.2 * Φ (joinTimeSpatial4 (f p.2 - p.1) p.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        refine (hw_prod_meas.mul hΦ_ind_meas).congr ?_
        have hae_s : ∀ᵐ p : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
            p.1 ∈ Set.Ioo τ τ₀ :=
          (MeasureTheory.Measure.quasiMeasurePreserving_fst
            (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
            (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_s] with p hp1
        by_cases hp2 : p.2 ∈ Metric.ball (0 : Vec3) r
        · have hpS : p ∈ S_open := ⟨hp1, hp2⟩
          simp [Set.indicator_of_mem hpS]
        · have hnot_ts : p.2 ∉ tsupport χ := fun hts => hp2 (hχ_sub hts)
          have hw0 : w p.2 = 0 := (hw_bd p.2).2 hnot_ts
          simp [hw0]
      obtain ⟨MΦ, hMΦ⟩ := hK_rect.exists_bound_of_continuousOn
        (hΦ_cont.comp hshear_cont.continuousOn fun p hp => hmem_U p.2 (hχ_sub hp.2) p.1 hp.1)
      let BΦ : ℝ := max MΦ 0
      have hBΦ_nn : 0 ≤ BΦ := le_max_right MΦ 0
      have hdom_int : Integrable
          (fun p : ℝ × Vec3 =>
            ((1 : ℝ) * ((tsupport χ).indicator (fun _ : Vec3 => Cw * BΦ) p.2)))
          (μ_s.prod (volume : Measure Vec3)) := by
        have hfin_s : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ_s := integrable_const (1 : ℝ)
        have h2 : Integrable ((tsupport χ).indicator (fun _ : Vec3 => Cw * BΦ))
            (volume : Measure Vec3) := by
          rw [integrable_indicator_iff (isClosed_tsupport χ).measurableSet]
          have hfin_χ : IsFiniteMeasure (volume.restrict (tsupport χ)) :=
            ⟨by simp [hχ_supp.measure_lt_top]⟩
          exact integrable_const (Cw * BΦ)
        exact h1.mul_prod h2
      refine hdom_int.mono' hmeas_prod ?_
      have hae_s : ∀ᵐ p : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
          p.1 ∈ Set.Ioo τ τ₀ :=
        (MeasureTheory.Measure.quasiMeasurePreserving_fst
          (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae_s] with p hp1
      simp only [one_mul, Real.norm_eq_abs, abs_mul]
      by_cases hp_ts : p.2 ∈ tsupport χ
      · rw [Set.indicator_of_mem hp_ts]
        have hpK : p ∈ Set.Icc τ τ₀ ×ˢ tsupport χ :=
          ⟨⟨le_of_lt hp1.1, le_of_lt hp1.2⟩, hp_ts⟩
        have hΦ_le : |Φ (joinTimeSpatial4 (f p.2 - p.1) p.2)| ≤ BΦ :=
          le_trans (by simpa [Real.norm_eq_abs] using hMΦ p hpK) (le_max_left MΦ 0)
        exact mul_le_mul (hw_bd p.2).1 hΦ_le (abs_nonneg _) hCw_nn
      · rw [Set.indicator_of_notMem hp_ts, (hw_bd p.2).2 hp_ts]
        simp
    obtain ⟨Mχ, hMχ⟩ := hχ_supp.exists_bound_of_continuousOn hχ_smooth.continuous.continuousOn
    let Cχ : ℝ := max Mχ 0
    have hχ_bd : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ y', |χ y'| ≤ Cw ∧ (y' ∉ tsupport χ → χ y' = 0) := by
      refine ⟨Cχ, le_max_right Mχ 0, fun y' => ⟨?_, image_eq_zero_of_notMem_tsupport⟩⟩
      by_cases hy' : y' ∈ tsupport χ
      · exact le_trans (by simpa [Real.norm_eq_abs] using hMχ y' hy') (le_max_left Mχ 0)
      · simp [image_eq_zero_of_notMem_tsupport hy', Cχ, le_max_right Mχ 0]
    have hdχ_cont : Continuous (fun y' : Vec3 => -fderiv ℝ χ y' (basisVec3 i)) :=
      ((hχ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).neg
    obtain ⟨Mdχ, hMdχ⟩ := hχ_supp.exists_bound_of_continuousOn hdχ_cont.continuousOn
    have hdχ_bd : ∃ Cw : ℝ, 0 ≤ Cw ∧
        ∀ y', |-fderiv ℝ χ y' (basisVec3 i)| ≤ Cw ∧
          (y' ∉ tsupport χ → -fderiv ℝ χ y' (basisVec3 i) = 0) := by
      refine ⟨max Mdχ 0, le_max_right Mdχ 0, fun y' => ⟨?_, ?_⟩⟩
      · by_cases hy' : y' ∈ tsupport χ
        · exact le_trans (by simpa [Real.norm_eq_abs] using hMdχ y' hy') (le_max_left Mdχ 0)
        · have hy_not : y' ∉ tsupport (fderiv ℝ χ) :=
            fun h => hy' (tsupport_fderiv_subset ℝ h)
          have h0 : fderiv ℝ χ y' = 0 := image_eq_zero_of_notMem_tsupport hy_not
          simp [h0, le_max_right Mdχ 0]
      · intro hy'
        have hy_not : y' ∉ tsupport (fderiv ℝ χ) :=
          fun h => hy' (tsupport_fderiv_subset ℝ h)
        have h0 : fderiv ℝ χ y' = 0 := image_eq_zero_of_notMem_tsupport hy_not
        simp [h0]
    have hdf_meas : AEStronglyMeasurable (fun y' : Vec3 => -fderiv ℝ f y' (basisVec3 i)) volume := by
      refine (aestronglyMeasurable_lineDeriv (𝕜 := ℝ) (v := basisVec3 i) hf.continuous volume).neg.congr ?_
      filter_upwards [hf.ae_differentiableAt] with y' hy'
      simp [hy'.lineDeriv_eq_fderiv]
    have hχdf_bd : ∃ Cw : ℝ, 0 ≤ Cw ∧
        ∀ y', |χ y' * (-fderiv ℝ f y' (basisVec3 i))| ≤ Cw ∧
          (y' ∉ tsupport χ → χ y' * (-fderiv ℝ f y' (basisVec3 i)) = 0) := by
      refine ⟨Cχ * (Kf : ℝ), mul_nonneg (le_max_right Mχ 0) Kf.2, fun y' => ⟨?_, ?_⟩⟩
      · rw [abs_mul, abs_neg]
        have h1 : |χ y'| ≤ Cχ := by
          by_cases hy' : y' ∈ tsupport χ
          · exact le_trans (by simpa [Real.norm_eq_abs] using hMχ y' hy') (le_max_left Mχ 0)
          · simp [image_eq_zero_of_notMem_tsupport hy', Cχ, le_max_right Mχ 0]
        have h2 : |fderiv ℝ f y' (basisVec3 i)| ≤ (Kf : ℝ) := by
          have ha : ‖fderiv ℝ f y'‖ ≤ (Kf : ℝ) := norm_fderiv_le_of_lipschitz ℝ hf
          have hb : |fderiv ℝ f y' (basisVec3 i)| ≤ ‖fderiv ℝ f y'‖ * ‖basisVec3 i‖ := by
            simpa [Real.norm_eq_abs] using (fderiv ℝ f y').le_opNorm (basisVec3 i)
          rw [norm_basisVec3, mul_one] at hb
          exact hb.trans ha
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right Mχ 0)
      · intro hy'; simp [image_eq_zero_of_notMem_tsupport hy']
    have hP1 := hprod_int_aux χ (pderiv4 i.succ H)
      hχ_smooth.continuous.aestronglyMeasurable hχ_bd (hpH_cont i.succ)
    have hP2 := hprod_int_aux (fun y' => -fderiv ℝ χ y' (basisVec3 i)) H
      hdχ_cont.aestronglyMeasurable hdχ_bd hH.continuousOn
    have hP3 := hprod_int_aux (fun y' => χ y' * (-fderiv ℝ f y' (basisVec3 i))) (pderiv4 0 H)
      (hχ_smooth.continuous.aestronglyMeasurable.mul hdf_meas) hχdf_bd (hpH_cont 0)
    have hlhs_swap :
        (∫ y' : Vec3, χ y' *
          (∫ s in Set.Ioo τ τ₀, pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y'))) =
        ∫ s in Set.Ioo τ τ₀,
          (∫ y' : Vec3, χ y' * pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y')) := by
      simp_rw [← integral_const_mul]
      exact (MeasureTheory.integral_integral_swap hP1).symm
    have hslice_int :
        (∫ s in Set.Ioo τ τ₀,
          (∫ y' : Vec3, χ y' * pderiv4 i.succ H (joinTimeSpatial4 (f y' - s) y'))) =
        (∫ s in Set.Ioo τ τ₀,
          ((∫ y' : Vec3, (-fderiv ℝ χ y' (basisVec3 i)) * H (joinTimeSpatial4 (f y' - s) y')) +
           (∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
             pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      exact hslice s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hsplit_s :
        (∫ s in Set.Ioo τ τ₀,
          ((∫ y' : Vec3, (-fderiv ℝ χ y' (basisVec3 i)) * H (joinTimeSpatial4 (f y' - s) y')) +
           (∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
             pderiv4 0 H (joinTimeSpatial4 (f y' - s) y')))) =
        (∫ s in Set.Ioo τ τ₀,
          (∫ y' : Vec3, (-fderiv ℝ χ y' (basisVec3 i)) * H (joinTimeSpatial4 (f y' - s) y'))) +
        (∫ s in Set.Ioo τ τ₀,
          (∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
            pderiv4 0 H (joinTimeSpatial4 (f y' - s) y'))) :=
      integral_add hP2.integral_prod_left hP3.integral_prod_left
    have hrhs_swap :
        (∫ s in Set.Ioo τ τ₀,
          (∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
            pderiv4 0 H (joinTimeSpatial4 (f y' - s) y'))) =
        ∫ y' : Vec3, χ y' * (-fderiv ℝ f y' (basisVec3 i)) *
          (H (joinTimeSpatial4 (f y' - τ) y') - H (joinTimeSpatial4 (f y' - τ₀) y')) := by
      rw [MeasureTheory.integral_integral_swap hP3]
      refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
      dsimp only
      rw [integral_const_mul]
      by_cases hy' : y' ∈ tsupport χ
      · rw [hftc_time y' (hχ_sub hy')]
      · have h0 : χ y' = 0 := image_eq_zero_of_notMem_tsupport hy'
        simp [h0]
    rw [hlhs_swap, hslice_int, hsplit_s, hrhs_swap, add_comm]

/-! ### 5. `L^p(0, τ₀)` Regularity of the Shifted-Graph Curvature Integral -/

private lemma memLp_mul_of_continuousOn_bounded
    {U : Set Vec4} (hU : IsOpen U) {ψ Φ : Vec4 → ℝ} {C : ℝ} {q : ℝ≥0∞}
    (hψ_cont : ContinuousOn ψ U) (hψ_bd : ∀ y ∈ U, |ψ y| ≤ C)
    (hΦ : MemLp Φ q (volume.restrict U)) :
    MemLp (fun y => ψ y * Φ y) q (volume.restrict U) := by
  have hm : AEStronglyMeasurable (fun y => ψ y * Φ y) (volume.restrict U) :=
    (hψ_cont.aestronglyMeasurable hU.measurableSet).mul hΦ.aestronglyMeasurable
  refine (hΦ.norm.const_mul (max C 0)).mono' hm ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (hψ_bd y hy) (le_max_left C 0)) (abs_nonneg _)

private lemma integrable_mul_of_continuousOn_bounded
    {U : Set Vec4} (hU : IsOpen U) {ψ Φ : Vec4 → ℝ} {C : ℝ}
    (hψ_cont : ContinuousOn ψ U) (hψ_bd : ∀ y ∈ U, |ψ y| ≤ C)
    (hΦ : Integrable Φ (volume.restrict U)) :
    Integrable (fun y => ψ y * Φ y) (volume.restrict U) := by
  rw [← memLp_one_iff_integrable] at hΦ ⊢
  exact memLp_mul_of_continuousOn_bounded hU hψ_cont hψ_bd hΦ

/-- Top-slice trace `τ ↦ ∫_{y'} W(y') H(f(y') - τ, y') dy'` lies in `L^p(0, τ₀)` whenever `W` is
bounded and compactly supported inside `ball 0 r` and `H ∈ C⁰(U_col) ∩ L^p(U_col)`. -/
lemma shiftedTopSlice_memLp
    {W : Vec3 → ℝ} {H : Vec4 → ℝ} {f : Vec3 → ℝ} {Kf : ℝ≥0}
    {K_supp : Set Vec3} {CW r τ₀ p q : ℝ}
    (hτ₀ : 0 < τ₀) (hp1 : 1 < p) (hpq : p.HolderConjugate q)
    (hf : LipschitzWith Kf f)
    (hK_supp : IsCompact K_supp) (hK_sub : K_supp ⊆ Metric.ball (0 : Vec3) r)
    (hw_meas : AEStronglyMeasurable W volume)
    (_hCW_nn : 0 ≤ CW)
    (hw_bd : ∀ y' : Vec3, |W y'| ≤ CW ∧ (y' ∉ K_supp → W y' = 0))
    (hH_cont : ContinuousOn H (underGraphCollar4 f r (2 * τ₀)))
    (hH_lp : MemLp H (ENNReal.ofReal p) (volume.restrict (underGraphCollar4 f r (2 * τ₀)))) :
    MemLp (fun τ : ℝ => ∫ y' : Vec3, W y' * H (joinTimeSpatial4 (f y' - τ) y'))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 τ₀)) := by
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let μ_τ : Measure ℝ := volume.restrict (Set.Ioo 0 τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 hf.continuous r (2 * τ₀)
  have hmem_U : ∀ τ ∈ Set.Ioo 0 τ₀, ∀ y' ∈ Metric.ball (0 : Vec3) r,
      joinTimeSpatial4 (f y' - τ) y' ∈ U_col := by
    intro τ hτ y' hy'
    refine ⟨by simpa using hy', ?_, ?_⟩
    · simp; linarith [hτ.1, hτ.2, hτ₀]
    · simp; linarith [hτ.1]
  have hshear_cont : Continuous (fun p_pair : ℝ × Vec3 =>
      joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) :=
    continuous_joinTimeSpatial4.comp
      (((hf.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)
  -- 1. Strong measurability of G(τ) on μ_τ via Fubini measurability
  have hG_meas : AEStronglyMeasurable
      (fun τ : ℝ => ∫ y' : Vec3, W y' * H (joinTimeSpatial4 (f y' - τ) y')) μ_τ := by
    let S_open : Set (ℝ × Vec3) := Set.Ioo 0 τ₀ ×ˢ Metric.ball (0 : Vec3) r
    have hS_meas : MeasurableSet S_open := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
    have hH_S : ContinuousOn
        (fun p_pair : ℝ × Vec3 => H (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)) S_open :=
      hH_cont.comp hshear_cont.continuousOn fun p_pair hp => hmem_U p_pair.1 hp.1 p_pair.2 hp.2
    have hH_ind : AEStronglyMeasurable
        (S_open.indicator fun p_pair : ℝ × Vec3 =>
          H (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
        (μ_τ.prod (volume : Measure Vec3)) := by
      rw [aestronglyMeasurable_indicator_iff hS_meas]
      exact hH_S.aestronglyMeasurable hS_meas
    have hw_prod : AEStronglyMeasurable (fun p_pair : ℝ × Vec3 => W p_pair.2)
        (μ_τ.prod (volume : Measure Vec3)) :=
      hw_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
    have hprod_meas : AEStronglyMeasurable
        (fun p_pair : ℝ × Vec3 => W p_pair.2 * H (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
        (μ_τ.prod (volume : Measure Vec3)) := by
      refine (hw_prod.mul hH_ind).congr ?_
      have hae_τ : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_τ.prod (volume : Measure Vec3)),
          p_pair.1 ∈ Set.Ioo 0 τ₀ :=
        (MeasureTheory.Measure.quasiMeasurePreserving_fst
          (μ := μ_τ) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae_τ] with p_pair hp1
      by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
      · have hpS : p_pair ∈ S_open := ⟨hp1, hp2⟩
        simp [Set.indicator_of_mem hpS]
      · have hnot_K : p_pair.2 ∉ K_supp := fun hK => hp2 (hK_sub hK)
        simp [(hw_bd p_pair.2).2 hnot_K]
    exact hprod_meas.integral_prod_right'
  -- 2. L^p norm finiteness via slicewise Hölder + Tonelli + graphShearEquiv4
  rw [memLp_iff]
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := hpq.symm.pos
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hG_meas,
    ENNReal.toReal_ofReal hp_pos.le]
  let u : Vec3 → ℝ≥0∞ := K_supp.indicator (fun _ => ENNReal.ofReal CW)
  let v : ℝ → Vec3 → ℝ≥0∞ := fun τ y' =>
    (Metric.ball (0 : Vec3) r).indicator
      (fun z' => ‖H (joinTimeSpatial4 (f z' - τ) z')‖ₑ) y'
  have hu_meas : Measurable u := measurable_const.indicator hK_supp.isClosed.measurableSet
  have hslice_le : ∀ τ ∈ Set.Ioo 0 τ₀,
      ‖∫ y' : Vec3, W y' * H (joinTimeSpatial4 (f y' - τ) y')‖ₑ ^ p ≤
        (((∫⁻ y' : Vec3, u y' ^ q) ^ (1 / q)) ^ p) *
          (∫⁻ y' in Metric.ball (0 : Vec3) r, ‖H (joinTimeSpatial4 (f y' - τ) y')‖ₑ ^ p) := by
    intro τ hτ
    have hv_aem : AEMeasurable (v τ) volume := by
      have hcont_slice : ContinuousOn
          (fun z' : Vec3 => H (joinTimeSpatial4 (f z' - τ) z')) (Metric.ball (0 : Vec3) r) :=
        hH_cont.comp
          (continuous_joinTimeSpatial4.comp
            ((hf.continuous.sub continuous_const).prodMk continuous_id)).continuousOn
          fun z' hz' => hmem_U τ hτ z' hz'
      have haes : AEStronglyMeasurable
          ((Metric.ball (0 : Vec3) r).indicator
            fun z' : Vec3 => H (joinTimeSpatial4 (f z' - τ) z')) volume := by
        rw [aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact hcont_slice.aestronglyMeasurable Metric.isOpen_ball.measurableSet
      have heq_v : v τ = fun y' =>
          ‖(Metric.ball (0 : Vec3) r).indicator
            (fun z' : Vec3 => H (joinTimeSpatial4 (f z' - τ) z')) y'‖ₑ := by
        ext y'
        by_cases hy' : y' ∈ Metric.ball (0 : Vec3) r <;> simp [v, hy']
      rw [heq_v]
      exact haes.enorm
    have h1 : ‖∫ y' : Vec3, W y' * H (joinTimeSpatial4 (f y' - τ) y')‖ₑ ≤
        ∫⁻ y' : Vec3, u y' * v τ y' := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y' => ?_)
      rw [enorm_mul]
      by_cases hyK : y' ∈ K_supp
      · have hyB : y' ∈ Metric.ball (0 : Vec3) r := hK_sub hyK
        simp only [u, v, Set.indicator_of_mem hyK, Set.indicator_of_mem hyB]
        rw [Real.enorm_eq_ofReal_abs]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hw_bd y').1) le_rfl
      · simp [(hw_bd y').2 hyK]
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm hu_meas.aemeasurable hv_aem
    have hpow := ENNReal.rpow_le_rpow (h1.trans h2) hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul (∫⁻ a : Vec3, v τ a ^ p),
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    have hv_pow : (∫⁻ y' : Vec3, v τ y' ^ p) =
        ∫⁻ y' in Metric.ball (0 : Vec3) r, ‖H (joinTimeSpatial4 (f y' - τ) y')‖ₑ ^ p := by
      have hpt : (fun y' : Vec3 => v τ y' ^ p) =
          (Metric.ball (0 : Vec3) r).indicator
            (fun z' : Vec3 => ‖H (joinTimeSpatial4 (f z' - τ) z')‖ₑ ^ p) := by
        ext y'
        by_cases hy' : y' ∈ Metric.ball (0 : Vec3) r
        · simp [v, Set.indicator_of_mem hy']
        · simp [v, Set.indicator_of_notMem hy', ENNReal.zero_rpow_of_pos hp_pos]
      rw [hpt, lintegral_indicator Metric.isOpen_ball.measurableSet]
    rwa [hv_pow] at hpow
  have hlint_le :
      (∫⁻ τ, ‖∫ y' : Vec3, W y' * H (joinTimeSpatial4 (f y' - τ) y')‖ₑ ^ p ∂μ_τ) ≤
        (((∫⁻ y' : Vec3, u y' ^ q) ^ (1 / q)) ^ p) *
          (∫⁻ τ, (∫⁻ y' in Metric.ball (0 : Vec3) r,
            ‖H (joinTimeSpatial4 (f y' - τ) y')‖ₑ ^ p) ∂μ_τ) := by
    rw [← lintegral_const_mul' _ _ (by
      have hu_pow : (fun y' : Vec3 => u y' ^ q) =
          K_supp.indicator (fun _ => (ENNReal.ofReal CW) ^ q) := by
        ext y'
        by_cases hy' : y' ∈ K_supp
        · simp [u, Set.indicator_of_mem hy']
        · simp [u, Set.indicator_of_notMem hy', ENNReal.zero_rpow_of_pos hq_pos]
      have hu_int : (∫⁻ y' : Vec3, u y' ^ q) < ⊤ := by
        rw [hu_pow, lintegral_indicator hK_supp.isClosed.measurableSet, lintegral_const,
          Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
          hK_supp.measure_lt_top
      exact (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_int.ne).ne).ne)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact hslice_le τ hτ
  refine lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top ?_ ?_)
  · have hu_pow : (fun y' : Vec3 => u y' ^ q) =
        K_supp.indicator (fun _ => (ENNReal.ofReal CW) ^ q) := by
      ext y'
      by_cases hy' : y' ∈ K_supp
      · simp [u, Set.indicator_of_mem hy']
      · simp [u, Set.indicator_of_notMem hy', ENNReal.zero_rpow_of_pos hq_pos]
    have hu_int : (∫⁻ y' : Vec3, u y' ^ q) < ⊤ := by
      rw [hu_pow, lintegral_indicator hK_supp.isClosed.measurableSet, lintegral_const,
        Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
        hK_supp.measure_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_int.ne).ne
  · let S_rect : Set (ℝ × Vec3) := Set.Ioo 0 τ₀ ×ˢ Metric.ball (0 : Vec3) r
    have hS_meas : MeasurableSet S_rect := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
    have hsub_S : graphShearEquiv4 f hf.continuous.measurable '' S_rect ⊆ U_col := by
      rintro _ ⟨⟨τ, y'⟩, ⟨hτ, hy'⟩, rfl⟩
      simpa [graphShearEquiv4_apply] using hmem_U τ hτ y' hy'
    have hcomp_lp : MemLp (H ∘ graphShearEquiv4 f hf.continuous.measurable)
        (ENNReal.ofReal p) (volume.restrict S_rect) :=
      memLp_comp_graphShearEquiv4 hf.continuous.measurable hS_meas hU_open.measurableSet hsub_S hH_lp
    have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hcomp_lp.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hfin
    have hprod_eq : (volume : Measure (ℝ × Vec3)).restrict S_rect =
        μ_τ.prod ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) r)) := by
      change ((volume : Measure ℝ).prod (volume : Measure Vec3)).restrict S_rect = _
      exact Measure.prod_restrict (Set.Ioo 0 τ₀) (Metric.ball (0 : Vec3) r) |>.symm
    have haes_rect : AEMeasurable
        (fun q_pair : ℝ × Vec3 => ‖(H ∘ graphShearEquiv4 f hf.continuous.measurable) q_pair‖ₑ ^ p)
        (μ_τ.prod ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) r))) := by
      rw [← hprod_eq]
      exact hcomp_lp.aestronglyMeasurable.enorm.pow_const p
    rw [hprod_eq, lintegral_prod _ haes_rect] at hfin
    simpa [Function.comp_apply, graphShearEquiv4_apply] using hfin

/-- Shifted-collar bulk integrals (both spatial-outer and time-outer order) lie in `L^q_exp(0, τ₀)`
for every exponent `q_exp` whenever `B ∈ C⁰(U_col) ∩ L¹(U_col)`. -/
lemma shiftedBulkIntegral_memLp
    {W : Vec3 → ℝ} {B : Vec4 → ℝ} {f : Vec3 → ℝ} {Kf : ℝ≥0}
    {K_supp : Set Vec3} {CW r τ₀ : ℝ} (q_exp : ℝ≥0∞)
    (hτ₀ : 0 < τ₀)
    (hf : LipschitzWith Kf f)
    (_hK_supp : IsCompact K_supp) (hK_sub : K_supp ⊆ Metric.ball (0 : Vec3) r)
    (hw_meas : AEStronglyMeasurable W volume)
    (_hCW_nn : 0 ≤ CW)
    (hw_bd : ∀ y' : Vec3, |W y'| ≤ CW ∧ (y' ∉ K_supp → W y' = 0))
    (_hB_cont : ContinuousOn B (underGraphCollar4 f r (2 * τ₀)))
    (hB_int : Integrable B (volume.restrict (underGraphCollar4 f r (2 * τ₀)))) :
    MemLp (fun τ : ℝ =>
        ∫ s in Set.Ioo τ τ₀, (∫ y' : Vec3, W y' * B (joinTimeSpatial4 (f y' - s) y')))
      q_exp (volume.restrict (Set.Ioo 0 τ₀)) ∧
    MemLp (fun τ : ℝ =>
        ∫ y' : Vec3, W y' * (∫ s in Set.Ioo τ τ₀, B (joinTimeSpatial4 (f y' - s) y')))
      q_exp (volume.restrict (Set.Ioo 0 τ₀)) := by
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let μ_τ : Measure ℝ := volume.restrict (Set.Ioo 0 τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 hf.continuous r (2 * τ₀)
  have hfin_τ : IsFiniteMeasure μ_τ := ⟨by simp [μ_τ]⟩
  let S_rect : Set (ℝ × Vec3) := Set.Ioo 0 τ₀ ×ˢ Metric.ball (0 : Vec3) r
  have hS_meas : MeasurableSet S_rect := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hsub_S : graphShearEquiv4 f hf.continuous.measurable '' S_rect ⊆ U_col := by
    rintro _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    refine ⟨by simpa [graphShearEquiv4_apply] using hy', ?_, ?_⟩
    · simp [graphShearEquiv4_apply]; linarith [hs.1, hs.2, hτ₀]
    · simp [graphShearEquiv4_apply]; linarith [hs.1]
  have hB_rect : Integrable (B ∘ graphShearEquiv4 f hf.continuous.measurable) (volume.restrict S_rect) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_comp_graphShearEquiv4 hf.continuous.measurable hS_meas hU_open.measurableSet hsub_S
      (memLp_one_iff_integrable.mpr hB_int)
  -- Lift B ∘ graphShearEquiv4 from S_rect to μ_τ.prod volume via indicator on ball 0 r
  have hprod_eq : (volume : Measure (ℝ × Vec3)).restrict S_rect =
      μ_τ.prod ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) r)) := by
    change ((volume : Measure ℝ).prod (volume : Measure Vec3)).restrict S_rect = _
    exact (Measure.prod_restrict (Set.Ioo 0 τ₀) (Metric.ball (0 : Vec3) r)).symm
  have hB_ind_int : Integrable
      (fun p_pair : ℝ × Vec3 =>
        (Metric.ball (0 : Vec3) r).indicator
          (fun z' => B (joinTimeSpatial4 (f z' - p_pair.1) z')) p_pair.2)
      (μ_τ.prod (volume : Measure Vec3)) := by
    have h1 : Integrable (B ∘ graphShearEquiv4 f hf.continuous.measurable)
        ((μ_τ.prod (volume : Measure Vec3)).restrict (Set.univ ×ˢ Metric.ball (0 : Vec3) r)) := by
      have hres : (μ_τ.prod (volume : Measure Vec3)).restrict
          (Set.univ ×ˢ Metric.ball (0 : Vec3) r) =
          μ_τ.prod ((volume : Measure Vec3).restrict (Metric.ball (0 : Vec3) r)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rwa [hres, ← hprod_eq]
    change IntegrableOn (B ∘ graphShearEquiv4 f hf.continuous.measurable)
      (Set.univ ×ˢ Metric.ball (0 : Vec3) r) (μ_τ.prod (volume : Measure Vec3)) at h1
    rw [← integrable_indicator_iff (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)] at h1
    refine h1.congr (Eventually.of_forall fun p_pair => ?_)
    by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
    · have hp : p_pair ∈ Set.univ ×ˢ Metric.ball (0 : Vec3) r := ⟨ trivial, hp2 ⟩
      simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp2, graphShearEquiv4_apply]
    · have hp : p_pair ∉ Set.univ ×ˢ Metric.ball (0 : Vec3) r := fun h => hp2 h.2
      simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp2]
  have hWB_int : Integrable
      (fun p_pair : ℝ × Vec3 => W p_pair.2 * B (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
      (μ_τ.prod (volume : Measure Vec3)) := by
    have hw_prod : AEStronglyMeasurable (fun p_pair : ℝ × Vec3 => W p_pair.2)
        (μ_τ.prod (volume : Measure Vec3)) :=
      hw_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
    have hm : AEStronglyMeasurable
        (fun p_pair : ℝ × Vec3 => W p_pair.2 * B (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
        (μ_τ.prod (volume : Measure Vec3)) := by
      refine (hw_prod.mul hB_ind_int.aestronglyMeasurable).congr (Eventually.of_forall fun p_pair => ?_)
      by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
      · simp [Set.indicator_of_mem hp2]
      · simp [(hw_bd p_pair.2).2 (fun hK => hp2 (hK_sub hK))]
    refine (hB_ind_int.norm.const_mul CW).mono' hm (Eventually.of_forall fun p_pair => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
    · rw [Set.indicator_of_mem hp2]
      exact mul_le_mul_of_nonneg_right (hw_bd p_pair.2).1 (abs_nonneg _)
    · simp [(hw_bd p_pair.2).2 (fun hK => hp2 (hK_sub hK)), Set.indicator_of_notMem hp2]
  let g_slice : ℝ → ℝ := fun s => ∫ y' : Vec3, W y' * B (joinTimeSpatial4 (f y' - s) y')
  have hg_int : Integrable g_slice μ_τ := hWB_int.integral_prod_left
  -- First component: time-outer integral of g_slice
  have hmem_time : MemLp (fun τ : ℝ => ∫ s in Set.Ioo τ τ₀, g_slice s) q_exp μ_τ := by
    let K_tri : Set (ℝ × ℝ) := {q_pair : ℝ × ℝ | q_pair.1 < q_pair.2}
    have hK_tri : MeasurableSet K_tri := (isOpen_lt continuous_fst continuous_snd).measurableSet
    have htri_meas : AEStronglyMeasurable
        (K_tri.indicator fun q_pair : ℝ × ℝ => g_slice q_pair.2) (μ_τ.prod μ_τ) :=
      (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd).indicator hK_tri
    have hF_meas : AEStronglyMeasurable (fun τ : ℝ => ∫ s in Set.Ioo τ τ₀, g_slice s) μ_τ := by
      refine htri_meas.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hset : Set.Ioo 0 τ₀ ∩ Set.Ioi τ = Set.Ioo τ τ₀ := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_trans hτ.1 h.1, h.2⟩, h.1⟩⟩
      have hind_eq : (fun s : ℝ => K_tri.indicator (fun q_pair : ℝ × ℝ => g_slice q_pair.2) (τ, s)) =
          (Set.Ioi τ).indicator g_slice := by
        ext s
        by_cases hs : τ < s
        · have h1 : (τ, s) ∈ K_tri := hs
          have h2 : s ∈ Set.Ioi τ := hs
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : (τ, s) ∉ K_tri := hs
          have h2 : s ∉ Set.Ioi τ := hs
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hind_eq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_comm, hset]
    refine MemLp.of_bound hF_meas (∫ s, ‖g_slice s‖ ∂μ_τ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    calc ‖∫ s in Set.Ioo τ τ₀, g_slice s‖
        ≤ ∫ s in Set.Ioo τ τ₀, ‖g_slice s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioo 0 τ₀, ‖g_slice s‖ := by
          refine setIntegral_mono_set hg_int.norm
            (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall (Set.Ioo_subset_Ioo_left hτ.1.le))
  refine ⟨hmem_time, (memLp_congr_ae ?_).mp hmem_time⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hWB_sub : Integrable
      (fun p_pair : ℝ × Vec3 => W p_pair.2 * B (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
      ((volume.restrict (Set.Ioo τ τ₀)).prod (volume : Measure Vec3)) :=
    hWB_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hτ.1.le) le_rfl) le_rfl)
  rw [MeasureTheory.integral_integral_swap hWB_sub]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  rw [integral_const_mul]

/-- Shifted-collar derivative integral `τ ↦ ∫_{y'} χ(y') ∫_τ^{τ₀} ∂_e H(f(y')-s, y') ds dy'` lies in
`L^p(0, τ₀)` whenever `H ∈ C¹(U_col) ∩ L^p(U_col)`. -/
lemma shiftedDerivIntegral_memLp
    {H : Vec4 → ℝ} {f : Vec3 → ℝ} {Kf : ℝ≥0} {χ : Vec3 → ℝ} {r τ₀ p q : ℝ}
    (hr : 0 < r) (hτ₀ : 0 < τ₀) (hp1 : 1 < p) (hpq : p.HolderConjugate q)
    (hf : LipschitzWith Kf f)
    (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Metric.ball (0 : Vec3) r)
    (hH_c1 : ContDiffOn ℝ 1 H (underGraphCollar4 f r (2 * τ₀)))
    (hH_lp : MemLp H (ENNReal.ofReal p) (volume.restrict (underGraphCollar4 f r (2 * τ₀))))
    (e : Fin 4) :
    MemLp (fun τ : ℝ =>
        ∫ y' : Vec3, χ y' *
          (∫ s in Set.Ioo τ τ₀, pderiv4 e H (joinTimeSpatial4 (f y' - s) y')))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 τ₀)) := by
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let K_col := closedUnderGraphCollar4 f r (2 * τ₀)
  let μ_τ : Measure ℝ := volume.restrict (Set.Ioo 0 τ₀)
  have hfin_τ : IsFiniteMeasure μ_τ := ⟨by simp [μ_τ]⟩
  have hK_comp : IsCompact K_col := isCompact_closedUnderGraphCollar4 hf.continuous r (2 * τ₀)
  have hfin_U : IsFiniteMeasure (volume.restrict U_col) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (underGraphCollar4_subset_closed f r (2 * τ₀)))
        hK_comp.measure_lt_top⟩
  have hH_int : Integrable H (volume.restrict U_col) :=
    hH_lp.integrable (by rw [ENNReal.one_le_ofReal]; linarith)
  -- Bounds and measurability for W_top(y') = χ(y') * boundaryNormalWeight4 f e y'
  obtain ⟨Mχ, hMχ⟩ := hχ_supp.exists_bound_of_continuousOn hχ_smooth.continuous.continuousOn
  let Cχ : ℝ := max Mχ 0
  have hCχ_nn : 0 ≤ Cχ := le_max_right Mχ 0
  have hχ_abs : ∀ y' : Vec3, |χ y'| ≤ Cχ := fun y' => by
    by_cases hy' : y' ∈ tsupport χ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMχ y' hy') (le_max_left Mχ 0)
    · simp [image_eq_zero_of_notMem_tsupport hy', hCχ_nn]
  have hbw_meas : AEStronglyMeasurable (boundaryNormalWeight4 f e) volume := by
    unfold boundaryNormalWeight4
    refine Fin.cases aestronglyMeasurable_const (fun i : Fin 3 => ?_) e
    refine (aestronglyMeasurable_lineDeriv (𝕜 := ℝ) (v := basisVec3 i) hf.continuous volume).neg.congr ?_
    filter_upwards [hf.ae_differentiableAt] with y' hy'
    simp [hy'.lineDeriv_eq_fderiv]
  let W_top : Vec3 → ℝ := fun y' => χ y' * boundaryNormalWeight4 f e y'
  have hW_top_meas : AEStronglyMeasurable W_top volume :=
    hχ_smooth.continuous.aestronglyMeasurable.mul hbw_meas
  have hW_top_bd : ∀ y' : Vec3,
      |W_top y'| ≤ Cχ * (1 + (Kf : ℝ)) ∧ (y' ∉ tsupport χ → W_top y' = 0) := by
    intro y'
    refine ⟨?_, fun hy' => by simp [W_top, image_eq_zero_of_notMem_tsupport hy']⟩
    dsimp [W_top]
    rw [abs_mul]
    exact mul_le_mul (hχ_abs y') (abs_boundaryNormalWeight4_le hf e y') (abs_nonneg _) hCχ_nn
  have htop_lp : MemLp
      (fun τ : ℝ => ∫ y' : Vec3, W_top y' * H (joinTimeSpatial4 (f y' - τ) y'))
      (ENNReal.ofReal p) μ_τ :=
    shiftedTopSlice_memLp hτ₀ hp1 hpq hf hχ_supp hχ_sub hW_top_meas
      (mul_nonneg hCχ_nn (by positivity)) hW_top_bd hH_c1.continuousOn hH_lp
  let c_bot : ℝ := ∫ y' : Vec3, W_top y' * H (joinTimeSpatial4 (f y' - τ₀) y')
  have hbot_lp : MemLp (fun _ : ℝ => c_bot) (ENNReal.ofReal p) μ_τ := memLp_const c_bot
  -- Cutoff derivative weight η_e(y')
  have hη_cont : Continuous (cutoffDerivWeight4 χ e) := by
    unfold cutoffDerivWeight4
    refine Fin.cases continuous_const (fun i : Fin 3 => ?_) e
    exact ((hχ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  obtain ⟨Mη, hMη⟩ := hχ_supp.exists_bound_of_continuousOn hη_cont.continuousOn
  let Cη : ℝ := max Mη 0
  have hη_bd : ∀ y' : Vec3,
      |cutoffDerivWeight4 χ e y'| ≤ Cη ∧ (y' ∉ tsupport χ → cutoffDerivWeight4 χ e y' = 0) := by
    intro y'
    have hnot_zero : y' ∉ tsupport χ → cutoffDerivWeight4 χ e y' = 0 := by
      intro hy'
      unfold cutoffDerivWeight4
      refine Fin.cases rfl (fun i : Fin 3 => ?_) e
      have hy_not : y' ∉ tsupport (fderiv ℝ χ) := fun h => hy' (tsupport_fderiv_subset ℝ h)
      simp [image_eq_zero_of_notMem_tsupport hy_not]
    refine ⟨?_, hnot_zero⟩
    by_cases hy' : y' ∈ tsupport χ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMη y' hy') (le_max_left Mη 0)
    · simp [hnot_zero hy', Cη, le_max_right Mη 0]
  have hbulk_lp : MemLp
      (fun τ : ℝ =>
        ∫ s in Set.Ioo τ τ₀,
          (∫ y' : Vec3, cutoffDerivWeight4 χ e y' * H (joinTimeSpatial4 (f y' - s) y')))
      (ENNReal.ofReal p) μ_τ :=
    (shiftedBulkIntegral_memLp (ENNReal.ofReal p) hτ₀ hf hχ_supp hχ_sub
      hη_cont.aestronglyMeasurable (le_max_right Mη 0) hη_bd hH_c1.continuousOn hH_int).1
  refine (memLp_congr_ae ?_).mp ((htop_lp.sub hbot_lp).add hbulk_lp)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [shifted_slice_pderiv4_ibp hr hτ₀ hτ hf hχ_smooth hχ_supp hχ_sub hH_c1 e]
  -- Split top - bottom slice integral on Vec3
  have hslice_int : ∀ s ∈ Set.Icc τ τ₀,
      Integrable (fun y' : Vec3 => W_top y' * H (joinTimeSpatial4 (f y' - s) y')) volume := by
    intro s hs
    have hmap_cont : Continuous (fun z' : Vec3 => joinTimeSpatial4 (f z' - s) z') :=
      continuous_joinTimeSpatial4.comp ((hf.continuous.sub continuous_const).prodMk continuous_id)
    have hbase : Integrable (fun y' : Vec3 =>
        χ y' * H (joinTimeSpatial4 (f y' - s) y')) volume :=
      integrable_mul_of_hasCompactSupport_continuousOn Metric.isOpen_ball
        hχ_smooth.continuous hχ_supp hχ_sub
        (hH_c1.continuousOn.comp hmap_cont.continuousOn fun y' hy' => by
          refine ⟨by simpa using hy', ?_, ?_⟩
          · simp; linarith [hs.1, hs.2, hτ.1, hτ.2, hτ₀]
          · simp; linarith [hs.1, hτ.1])
    have hm : AEStronglyMeasurable
        (fun y' : Vec3 => W_top y' * H (joinTimeSpatial4 (f y' - s) y')) volume := by
      have hrew : (fun y' : Vec3 => W_top y' * H (joinTimeSpatial4 (f y' - s) y')) =
          fun y' : Vec3 => (χ y' * H (joinTimeSpatial4 (f y' - s) y')) *
            boundaryNormalWeight4 f e y' := by ext y'; dsimp [W_top]; ring
      rw [hrew]
      exact hbase.aestronglyMeasurable.mul hbw_meas
    refine (hbase.norm.const_mul (1 + (Kf : ℝ))).mono' hm (Eventually.of_forall fun y' => ?_)
    dsimp [W_top]
    simp only [abs_mul]
    calc |χ y'| * |boundaryNormalWeight4 f e y'| * |H (joinTimeSpatial4 (f y' - s) y')|
        = |boundaryNormalWeight4 f e y'| * (|χ y'| * |H (joinTimeSpatial4 (f y' - s) y')|) := by ring
      _ ≤ (1 + (Kf : ℝ)) * (|χ y'| * |H (joinTimeSpatial4 (f y' - s) y')|) :=
          mul_le_mul_of_nonneg_right (abs_boundaryNormalWeight4_le hf e y') (by positivity)
  have hsub_slice :
      (∫ y' : Vec3, W_top y' *
        (H (joinTimeSpatial4 (f y' - τ) y') - H (joinTimeSpatial4 (f y' - τ₀) y'))) =
      (∫ y' : Vec3, W_top y' * H (joinTimeSpatial4 (f y' - τ) y')) - c_bot := by
    have hpt : (fun y' : Vec3 => W_top y' *
        (H (joinTimeSpatial4 (f y' - τ) y') - H (joinTimeSpatial4 (f y' - τ₀) y'))) =
        fun y' : Vec3 =>
          W_top y' * H (joinTimeSpatial4 (f y' - τ) y') -
          W_top y' * H (joinTimeSpatial4 (f y' - τ₀) y') := by ext y'; ring
    rw [hpt, integral_sub (hslice_int τ ⟨le_rfl, hτ.2.le⟩) (hslice_int τ₀ ⟨hτ.2.le, le_rfl⟩)]
  dsimp only [Pi.add_apply, Pi.sub_apply]
  change ((∫ y' : Vec3, W_top y' * H (joinTimeSpatial4 (f y' - τ) y')) - c_bot) +
      (∫ s in Set.Ioo τ τ₀,
        (∫ y' : Vec3, cutoffDerivWeight4 χ e y' * H (joinTimeSpatial4 (f y' - s) y'))) = _
  rw [← hsub_slice]

/-- **Main Analytical `L^p(0, τ₀)` Regularity Theorem (`2 ≤ p < ∞`):**
Under `C⁰ ∩ W^{1,p}_{loc}` chart regularity of `g_chart` (`C^∞` on the open under-graph collar
`U_col = underGraphCollar4 f r (2 * τ₀)` with bounded metric components `|g_chart y μ ν| ≤ Cg`,
bounded inverse `|(g_chart y)⁻¹ μ ν| ≤ 2`, nonvanishing determinant `(g_chart y).det ≠ 0`, and
`L^p` distributional derivatives `D` on `K_col = closedUnderGraphCollar4 f r (2 * τ₀)`) and
`C¹ ∩ L^∞` test tensor `T_test` with conjugate-exponent derivatives
`pderiv4 e T_test ∈ L^q(U_col)` (`p.HolderConjugate q`), the shifted-graph Riemann curvature
integral `τ ↦ shiftedCurvatureIntegral4 g_chart T_test f χ τ₀ τ` lies in `L^p(0, τ₀)`. -/
theorem shiftedCurvatureIntegral4_memLp
    {g_chart : Sym2Field4}
    {D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ}
    {c_target : Set Vec4}
    {T_test : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {f : Vec3 → ℝ} {Kf : ℝ≥0} {χ : Vec3 → ℝ}
    {r τ₀ p q Cg CT : ℝ}
    (hr : 0 < r) (hτ₀ : 0 < τ₀)
    (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (hf : LipschitzWith Kf f)
    (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Metric.ball (0 : Vec3) r)
    (hK_sub : closedUnderGraphCollar4 f r (2 * τ₀) ⊆ c_target)
    (hg_smooth : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) (underGraphCollar4 f r (2 * τ₀)))
    (hg_bound : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), ∀ μ ν : Fin 4, |g_chart y μ ν| ≤ Cg)
    (hinv_bound : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), ∀ μ ν : Fin 4, |(g_chart y)⁻¹ μ ν| ≤ 2)
    (hdet_ne : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), (g_chart y).det ≠ 0)
    (hD_lp : ∀ σ μ ν : Fin 4,
      MemLp (D σ μ ν) (ENNReal.ofReal p)
        (volume.restrict (closedUnderGraphCollar4 f r (2 * τ₀))))
    (hD_weak : ∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ c_target →
      ∀ σ μ ν : Fin 4,
        (∫ y : Vec4, g_chart y μ ν * pderiv4 σ φ y) = -(∫ y : Vec4, D σ μ ν y * φ y))
    (hT_c1 : ∀ a b c d : Fin 4,
      ContDiffOn ℝ 1 (fun y => T_test y a b c d) (underGraphCollar4 f r (2 * τ₀)))
    (hT_bound : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), ∀ a b c d : Fin 4, |T_test y a b c d| ≤ CT)
    (hdT_lq : ∀ e a b c d : Fin 4,
      MemLp (pderiv4 e (fun y => T_test y a b c d)) (ENNReal.ofReal q)
        (volume.restrict (underGraphCollar4 f r (2 * τ₀)))) :
    MemLp (shiftedCurvatureIntegral4 g_chart T_test f χ τ₀)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 τ₀)) := by
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let K_col := closedUnderGraphCollar4 f r (2 * τ₀)
  let μ_U : Measure Vec4 := volume.restrict U_col
  let μ_τ : Measure ℝ := volume.restrict (Set.Ioo 0 τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 hf.continuous r (2 * τ₀)
  have hUK : U_col ⊆ K_col := underGraphCollar4_subset_closed f r (2 * τ₀)
  have hK_comp : IsCompact K_col := isCompact_closedUnderGraphCollar4 hf.continuous r (2 * τ₀)
  have hfin_U : IsFiniteMeasure μ_U :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  have hp1 : 1 < p := by linarith
  -- Step 1: pderiv4 σ (g_chart · μ ν) ∈ L^p(U_col) and L^2(U_col)
  have hdg_lp : ∀ σ μ ν : Fin 4,
      MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal p) μ_U := by
    intro σ μ ν
    have hD_U : MemLp (D σ μ ν) (ENNReal.ofReal p) μ_U :=
      (hD_lp σ μ ν).mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := weakDeriv_ae_eq_pderiv4_on_open σ hU_open (hUK.trans hK_sub)
      ((hg_smooth μ ν).of_le (by simp))
      (fun K hK_c hKU => by
        have hfin_K : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_c.measure_lt_top]⟩
        exact ((hD_lp σ μ ν).mono_measure
          (Measure.restrict_mono (hKU.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; linarith))
      (fun φ hφ1 hφ2 hφ3 => hD_weak φ hφ1 hφ2 hφ3 σ μ ν)
    refine (memLp_congr_ae ?_).mp hD_U
    rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
    exact hae
  have hdg_l2 : ∀ σ μ ν : Fin 4,
      MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal 2) μ_U :=
    fun σ μ ν => (hdg_lp σ μ ν).mono_exponent (ENNReal.ofReal_le_ofReal hp2)
  -- Step 2: christoffel4 g_chart · lam u v ∈ C^∞(U_col) ∩ L^p(U_col) ∩ L^2(U_col)
  have hchris_smooth : ∀ lam u v : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g_chart z lam u v) U_col :=
    fun lam u v => contDiffOn_christoffel4 hU_open hg_smooth hdet_ne lam u v
  have hchris_lp : ∀ lam u v : Fin 4,
      MemLp (fun z => christoffel4 g_chart z lam u v) (ENNReal.ofReal p) μ_U := by
    intro lam u v
    have hsum_lp : MemLp
        (fun z => ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ‖pderiv4 σ (fun w => g_chart w μ ν) z‖)
        (ENNReal.ofReal p) μ_U :=
      memLp_finsetSum Finset.univ fun σ _ =>
        memLp_finsetSum Finset.univ fun μ _ =>
          memLp_finsetSum Finset.univ fun ν _ => (hdg_lp σ μ ν).norm
    have hm : AEStronglyMeasurable (fun z => christoffel4 g_chart z lam u v) μ_U :=
      (hchris_smooth lam u v).continuousOn.aestronglyMeasurable hU_open.measurableSet
    refine (hsum_lp.const_mul 3).mono' hm ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using abs_christoffel4_le_sum_pderiv4 (hinv_bound z hz) lam u v
  have hchris_l2 : ∀ lam u v : Fin 4,
      MemLp (fun z => christoffel4 g_chart z lam u v) (ENNReal.ofReal 2) μ_U :=
    fun lam u v => (hchris_lp lam u v).mono_exponent (ENNReal.ofReal_le_ofReal hp2)
  -- Step 3: Cutoff bounds for χ
  obtain ⟨Mχ, hMχ⟩ := hχ_supp.exists_bound_of_continuousOn hχ_smooth.continuous.continuousOn
  let Cχ : ℝ := max Mχ 0
  have hχ_bd : ∀ y' : Vec3, |χ y'| ≤ Cχ ∧ (y' ∉ tsupport χ → χ y' = 0) := fun y' => by
    refine ⟨?_, image_eq_zero_of_notMem_tsupport⟩
    by_cases hy' : y' ∈ tsupport χ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMχ y' hy') (le_max_left Mχ 0)
    · simp [image_eq_zero_of_notMem_tsupport hy', Cχ, le_max_right Mχ 0]
  -- Step 4: Termwise decomposition (a, b, c, d, lam) into pderiv4 a H₁ - pderiv4 b H₂ + Bulk
  let H_term : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ :=
    fun a b c d lam u v z =>
      (T_test z a b c d * g_chart z d lam) * christoffel4 g_chart z lam u v
  let B_sub : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ :=
    fun e a b c d lam u v z =>
      pderiv4 e (fun w => T_test w a b c d) z * (g_chart z d lam * christoffel4 g_chart z lam u v) +
      T_test z a b c d * (pderiv4 e (fun w => g_chart w d lam) z * christoffel4 g_chart z lam u v)
  let Q_quad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ :=
    fun a b c d lam z =>
      T_test z a b c d *
        (g_chart z d lam *
          ∑ rho : Fin 4,
            (christoffel4 g_chart z lam a rho * christoffel4 g_chart z rho b c -
             christoffel4 g_chart z lam b rho * christoffel4 g_chart z rho a c))
  let Bulk_term : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ :=
    fun a b c d lam z =>
      -B_sub a a b c d lam b c z + B_sub b a b c d lam a c z + Q_quad a b c d lam z
  have hH_c1 : ∀ a b c d lam u v : Fin 4, ContDiffOn ℝ 1 (H_term a b c d lam u v) U_col :=
    fun a b c d lam u v =>
      ((hT_c1 a b c d).mul ((hg_smooth d lam).of_le (by simp))).mul
        ((hchris_smooth lam u v).of_le (by simp))
  have hH_lp : ∀ a b c d lam u v : Fin 4,
      MemLp (H_term a b c d lam u v) (ENNReal.ofReal p) μ_U := by
    intro a b c d lam u v
    have h1 : MemLp (fun z => g_chart z d lam * christoffel4 g_chart z lam u v)
        (ENNReal.ofReal p) μ_U :=
      memLp_mul_of_continuousOn_bounded hU_open (hg_smooth d lam).continuousOn
        (fun y hy => hg_bound y hy d lam) (hchris_lp lam u v)
    have h2 : MemLp (fun z => T_test z a b c d *
        (g_chart z d lam * christoffel4 g_chart z lam u v)) (ENNReal.ofReal p) μ_U :=
      memLp_mul_of_continuousOn_bounded hU_open (hT_c1 a b c d).continuousOn
        (fun y hy => hT_bound y hy a b c d) h1
    refine (memLp_congr_ae (Eventually.of_forall fun z => ?_)).mp h2
    dsimp [H_term]; ring
  have hB_sub_cont : ∀ e a b c d lam u v : Fin 4,
      ContinuousOn (B_sub e a b c d lam u v) U_col := by
    intro e a b c d lam u v
    have hdT_cont : ContinuousOn (pderiv4 e (fun w => T_test w a b c d)) U_col := by
      intro z hz
      exact (contDiffAt_pderiv4 (n := 0) e ((hT_c1 a b c d).contDiffAt (hU_open.mem_nhds hz))
        (by simp)).continuousAt.continuousWithinAt
    have hdg_cont : ContinuousOn (pderiv4 e (fun w => g_chart w d lam)) U_col :=
      (contDiffOn_pderiv4_top e hU_open (hg_smooth d lam)).continuousOn
    exact (hdT_cont.mul ((hg_smooth d lam).continuousOn.mul (hchris_smooth lam u v).continuousOn)).add
      ((hT_c1 a b c d).continuousOn.mul (hdg_cont.mul (hchris_smooth lam u v).continuousOn))
  have hB_sub_int : ∀ e a b c d lam u v : Fin 4,
      Integrable (B_sub e a b c d lam u v) μ_U := by
    intro e a b c d lam u v
    have hg_chris_lp : MemLp (fun z => g_chart z d lam * christoffel4 g_chart z lam u v)
        (ENNReal.ofReal p) μ_U :=
      memLp_mul_of_continuousOn_bounded hU_open (hg_smooth d lam).continuousOn
        (fun y hy => hg_bound y hy d lam) (hchris_lp lam u v)
    have ht1 : Integrable
        (fun z => pderiv4 e (fun w => T_test w a b c d) z *
          (g_chart z d lam * christoffel4 g_chart z lam u v)) μ_U :=
      integrable_mul_of_memLp_holderConjugate hpq (hdT_lq e a b c d) hg_chris_lp
    have hdg_chris : Integrable
        (fun z => pderiv4 e (fun w => g_chart w d lam) z * christoffel4 g_chart z lam u v) μ_U :=
      integrable_mul_of_memLp_holderConjugate Real.HolderConjugate.two_two
        (hdg_l2 e d lam) (hchris_l2 lam u v)
    have ht2 : Integrable
        (fun z => T_test z a b c d *
          (pderiv4 e (fun w => g_chart w d lam) z * christoffel4 g_chart z lam u v)) μ_U :=
      integrable_mul_of_continuousOn_bounded hU_open (hT_c1 a b c d).continuousOn
        (fun y hy => hT_bound y hy a b c d) hdg_chris
    exact ht1.add ht2
  have hQ_cont : ∀ a b c d lam : Fin 4, ContinuousOn (Q_quad a b c d lam) U_col := by
    intro a b c d lam
    refine (hT_c1 a b c d).continuousOn.mul ((hg_smooth d lam).continuousOn.mul ?_)
    exact continuousOn_finsetSum Finset.univ fun rho _ =>
      ((hchris_smooth lam a rho).continuousOn.mul (hchris_smooth rho b c).continuousOn).sub
        ((hchris_smooth lam b rho).continuousOn.mul (hchris_smooth rho a c).continuousOn)
  have hQ_int : ∀ a b c d lam : Fin 4, Integrable (Q_quad a b c d lam) μ_U := by
    intro a b c d lam
    have hsum_int : Integrable
        (fun z => ∑ rho : Fin 4,
          (christoffel4 g_chart z lam a rho * christoffel4 g_chart z rho b c -
           christoffel4 g_chart z lam b rho * christoffel4 g_chart z rho a c)) μ_U :=
      integrable_finsetSum Finset.univ fun rho _ =>
        (integrable_mul_of_memLp_holderConjugate Real.HolderConjugate.two_two
          (hchris_l2 lam a rho) (hchris_l2 rho b c)).sub
        (integrable_mul_of_memLp_holderConjugate Real.HolderConjugate.two_two
          (hchris_l2 lam b rho) (hchris_l2 rho a c))
    exact integrable_mul_of_continuousOn_bounded hU_open (hT_c1 a b c d).continuousOn
      (fun y hy => hT_bound y hy a b c d)
      (integrable_mul_of_continuousOn_bounded hU_open (hg_smooth d lam).continuousOn
        (fun y hy => hg_bound y hy d lam) hsum_int)
  have hBulk_cont : ∀ a b c d lam : Fin 4, ContinuousOn (Bulk_term a b c d lam) U_col :=
    fun a b c d lam =>
      ((hB_sub_cont a a b c d lam b c).neg.add (hB_sub_cont b a b c d lam a c)).add
        (hQ_cont a b c d lam)
  have hBulk_int : ∀ a b c d lam : Fin 4, Integrable (Bulk_term a b c d lam) μ_U :=
    fun a b c d lam =>
      ((hB_sub_int a a b c d lam b c).neg.add (hB_sub_int b a b c d lam a c)).add
        (hQ_int a b c d lam)
  -- Pointwise Riemann product-rule decomposition on U_col
  have hdecomp_U : ∀ z ∈ U_col, ∀ a b c d lam : Fin 4,
      T_test z a b c d * (g_chart z d lam * riemann4 g_chart z lam c a b) =
        pderiv4 a (H_term a b c d lam b c) z -
        pderiv4 b (H_term a b c d lam a c) z +
        Bulk_term a b c d lam z := by
    intro z hz a b c d lam
    have hdT : DifferentiableAt ℝ (fun w => T_test w a b c d) z :=
      ((hT_c1 a b c d).contDiffAt (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
    have hdg : DifferentiableAt ℝ (fun w => g_chart w d lam) z :=
      (((hg_smooth d lam).contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
    have hdc1 : DifferentiableAt ℝ (fun w => christoffel4 g_chart w lam b c) z :=
      (((hchris_smooth lam b c).contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
    have hdc2 : DifferentiableAt ℝ (fun w => christoffel4 g_chart w lam a c) z :=
      (((hchris_smooth lam a c).contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
    have hp1_eq : pderiv4 a (H_term a b c d lam b c) z =
        B_sub a a b c d lam b c z +
          T_test z a b c d * g_chart z d lam *
            pderiv4 a (fun w => christoffel4 g_chart w lam b c) z := by
      dsimp [H_term, B_sub]
      rw [pderiv4_mul (hdT.fun_mul hdg) hdc1 a, pderiv4_mul hdT hdg a]
      ring
    have hp2_eq : pderiv4 b (H_term a b c d lam a c) z =
        B_sub b a b c d lam a c z +
          T_test z a b c d * g_chart z d lam *
            pderiv4 b (fun w => christoffel4 g_chart w lam a c) z := by
      dsimp [H_term, B_sub]
      rw [pderiv4_mul (hdT.fun_mul hdg) hdc2 b, pderiv4_mul hdT hdg b]
      ring
    rw [hp1_eq, hp2_eq]
    dsimp [Bulk_term, Q_quad, riemann4]
    ring
  -- Step 5: Each 5-tuple (a, b, c, d, lam) integral is in L^p(0, τ₀)
  let I_term : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ :=
    fun a b c d lam τ =>
      ∫ y' : Vec3, χ y' *
        (∫ s in Set.Ioo τ τ₀,
          T_test (joinTimeSpatial4 (f y' - s) y') a b c d *
            (g_chart (joinTimeSpatial4 (f y' - s) y') d lam *
              riemann4 g_chart (joinTimeSpatial4 (f y' - s) y') lam c a b))
  have hI_term_lp : ∀ a b c d lam : Fin 4,
      MemLp (I_term a b c d lam) (ENNReal.ofReal p) μ_τ := by
    intro a b c d lam
    have h1 := shiftedDerivIntegral_memLp hr hτ₀ hp1 hpq hf hχ_smooth hχ_supp hχ_sub
      (hH_c1 a b c d lam b c) (hH_lp a b c d lam b c) a
    have h2 := shiftedDerivIntegral_memLp hr hτ₀ hp1 hpq hf hχ_smooth hχ_supp hχ_sub
      (hH_c1 a b c d lam a c) (hH_lp a b c d lam a c) b
    have h3 := (shiftedBulkIntegral_memLp (ENNReal.ofReal p) hτ₀ hf hχ_supp hχ_sub
      hχ_smooth.continuous.aestronglyMeasurable (le_max_right Mχ 0) hχ_bd
      (hBulk_cont a b c d lam) (hBulk_int a b c d lam)).2
    refine (memLp_congr_ae ?_).mp ((h1.sub h2).add h3)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hmem_U : ∀ y' ∈ Metric.ball (0 : Vec3) r, ∀ s ∈ Set.Icc τ τ₀,
        joinTimeSpatial4 (f y' - s) y' ∈ U_col := by
      intro y' hy' s hs
      refine ⟨by simpa using hy', ?_, ?_⟩
      · simp; linarith [hs.1, hs.2, hτ.1, hτ.2, hτ₀]
      · simp; linarith [hs.1, hτ.1]
    have hpH1_cont : ContinuousOn (pderiv4 a (H_term a b c d lam b c)) U_col := by
      intro z hz
      exact (contDiffAt_pderiv4 (n := 0) a
        ((hH_c1 a b c d lam b c).contDiffAt (hU_open.mem_nhds hz))
        (by simp)).continuousAt.continuousWithinAt
    have hpH2_cont : ContinuousOn (pderiv4 b (H_term a b c d lam a c)) U_col := by
      intro z hz
      exact (contDiffAt_pderiv4 (n := 0) b
        ((hH_c1 a b c d lam a c).contDiffAt (hU_open.mem_nhds hz))
        (by simp)).continuousAt.continuousWithinAt
    -- Helper: for any Φ continuous on U_col, y' ↦ χ y' * ∫_{Ioo τ τ₀} Φ(f y' - s, y') ds is integrable
    have houter_int : ∀ Φ : Vec4 → ℝ, ContinuousOn Φ U_col →
        Integrable (fun y' : Vec3 =>
          χ y' * (∫ s in Set.Ioo τ τ₀, Φ (joinTimeSpatial4 (f y' - s) y'))) volume := by
      intro Φ hΦ
      have hshear : Continuous (fun p_pair : ℝ × Vec3 =>
          joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) :=
        continuous_joinTimeSpatial4.comp
          (((hf.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)
      obtain ⟨MΦ, hMΦ⟩ := (isCompact_Icc.prod hχ_supp).exists_bound_of_continuousOn
        (hΦ.comp hshear.continuousOn fun p_pair hp => hmem_U p_pair.2 (hχ_sub hp.2) p_pair.1 hp.1)
      let BΦ : ℝ := max MΦ 0
      -- Use product integrability on Ioo τ τ₀ × Vec3 and .integral_prod_right
      let μ_s : Measure ℝ := volume.restrict (Set.Ioo τ τ₀)
      have hfin_s : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
      let S_open : Set (ℝ × Vec3) := Set.Ioo τ τ₀ ×ˢ Metric.ball (0 : Vec3) r
      have hS_meas : MeasurableSet S_open := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
      have hΦ_ind : AEStronglyMeasurable
          (S_open.indicator fun p_pair : ℝ × Vec3 =>
            Φ (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        rw [aestronglyMeasurable_indicator_iff hS_meas]
        exact (hΦ.comp hshear.continuousOn fun p_pair hp =>
          hmem_U p_pair.2 hp.2 p_pair.1 ⟨hp.1.1.le, hp.1.2.le⟩).aestronglyMeasurable hS_meas
      have hχ_prod : AEStronglyMeasurable (fun p_pair : ℝ × Vec3 => χ p_pair.2)
          (μ_s.prod (volume : Measure Vec3)) :=
        hχ_smooth.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hm_prod : AEStronglyMeasurable
          (fun p_pair : ℝ × Vec3 => χ p_pair.2 *
            Φ (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        refine (hχ_prod.mul hΦ_ind).congr ?_
        have hae_s : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
            p_pair.1 ∈ Set.Ioo τ τ₀ :=
          (MeasureTheory.Measure.quasiMeasurePreserving_fst
            (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
            (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_s] with p_pair hp1
        by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
        · have hpS : p_pair ∈ S_open := ⟨hp1, hp2⟩
          simp [Set.indicator_of_mem hpS]
        · simp [image_eq_zero_of_notMem_tsupport (fun hts => hp2 (hχ_sub hts))]
      have hdom : Integrable
          (fun p_pair : ℝ × Vec3 =>
            (1 : ℝ) * (tsupport χ).indicator (fun _ => Cχ * BΦ) p_pair.2)
          (μ_s.prod (volume : Measure Vec3)) := by
        have h1_s : Integrable (fun _ : ℝ => (1 : ℝ)) μ_s := integrable_const (1 : ℝ)
        have h2_χ : Integrable ((tsupport χ).indicator (fun _ : Vec3 => Cχ * BΦ)) volume := by
          rw [integrable_indicator_iff (isClosed_tsupport χ).measurableSet]
          have hfin_χ : IsFiniteMeasure (volume.restrict (tsupport χ)) :=
            ⟨by simp [hχ_supp.measure_lt_top]⟩
          exact integrable_const (Cχ * BΦ)
        exact h1_s.mul_prod h2_χ
      have hint_prod : Integrable
          (fun p_pair : ℝ × Vec3 => χ p_pair.2 *
            Φ (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        refine hdom.mono' hm_prod ?_
        have hae_s : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
            p_pair.1 ∈ Set.Ioo τ τ₀ :=
          (MeasureTheory.Measure.quasiMeasurePreserving_fst
            (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
            (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_s] with p_pair hp1
        simp only [one_mul, Real.norm_eq_abs, abs_mul]
        by_cases hp_ts : p_pair.2 ∈ tsupport χ
        · rw [Set.indicator_of_mem hp_ts]
          have hΦ_le : |Φ (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)| ≤ BΦ := by
            have hb : |Φ (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)| ≤ MΦ := by
              simpa [Real.norm_eq_abs] using hMΦ p_pair ⟨⟨hp1.1.le, hp1.2.le⟩, hp_ts⟩
            exact le_trans hb (le_max_left MΦ 0)
          exact mul_le_mul (hχ_bd p_pair.2).1 hΦ_le (abs_nonneg _) (le_max_right Mχ 0)
        · simp [Set.indicator_of_notMem hp_ts, image_eq_zero_of_notMem_tsupport hp_ts]
      have hright := (integrable_swap_iff.mpr hint_prod).integral_prod_left
      refine hright.congr (Eventually.of_forall fun y' => ?_)
      dsimp only [Function.comp_apply, Prod.swap]
      rw [integral_const_mul]
    have ho1 := houter_int _ hpH1_cont
    have ho2 := houter_int _ hpH2_cont
    have ho3 := houter_int _ (hBulk_cont a b c d lam)
    have ho12 : Integrable (fun y' : Vec3 =>
        χ y' * (∫ s in Set.Ioo τ τ₀,
          pderiv4 a (H_term a b c d lam b c) (joinTimeSpatial4 (f y' - s) y')) -
        χ y' * (∫ s in Set.Ioo τ τ₀,
          pderiv4 b (H_term a b c d lam a c) (joinTimeSpatial4 (f y' - s) y'))) volume :=
      ho1.sub ho2
    dsimp only [Pi.add_apply, Pi.sub_apply, I_term]
    rw [← integral_sub ho1 ho2, ← integral_add ho12 ho3]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only [Pi.sub_apply]
    by_cases hy' : y' ∈ tsupport χ
    · have hy_ball : y' ∈ Metric.ball (0 : Vec3) r := hχ_sub hy'
      have hpath_cont : Continuous (fun s : ℝ => joinTimeSpatial4 (f y' - s) y') :=
        continuous_joinTimeSpatial4.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
      have hs_int : ∀ Φ : Vec4 → ℝ, ContinuousOn Φ U_col →
          IntegrableOn (fun s : ℝ => Φ (joinTimeSpatial4 (f y' - s) y')) (Set.Ioo τ τ₀) volume := by
        intro Φ hΦ
        exact ((hΦ.comp hpath_cont.continuousOn fun s hs => hmem_U y' hy_ball s hs).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have hi1 := hs_int _ hpH1_cont
      have hi2 := hs_int _ hpH2_cont
      have hi3 := hs_int _ (hBulk_cont a b c d lam)
      have hcomb :
          χ y' * (∫ s in Set.Ioo τ τ₀,
            pderiv4 a (H_term a b c d lam b c) (joinTimeSpatial4 (f y' - s) y')) -
          χ y' * (∫ s in Set.Ioo τ τ₀,
            pderiv4 b (H_term a b c d lam a c) (joinTimeSpatial4 (f y' - s) y')) +
          χ y' * (∫ s in Set.Ioo τ τ₀,
            Bulk_term a b c d lam (joinTimeSpatial4 (f y' - s) y')) =
          χ y' * ((∫ s in Set.Ioo τ τ₀,
            pderiv4 a (H_term a b c d lam b c) (joinTimeSpatial4 (f y' - s) y')) -
            (∫ s in Set.Ioo τ τ₀,
            pderiv4 b (H_term a b c d lam a c) (joinTimeSpatial4 (f y' - s) y')) +
            (∫ s in Set.Ioo τ τ₀,
            Bulk_term a b c d lam (joinTimeSpatial4 (f y' - s) y'))) := by ring
      have hi12 : IntegrableOn (fun s : ℝ =>
          pderiv4 a (H_term a b c d lam b c) (joinTimeSpatial4 (f y' - s) y') -
          pderiv4 b (H_term a b c d lam a c) (joinTimeSpatial4 (f y' - s) y'))
          (Set.Ioo τ τ₀) volume := hi1.sub hi2
      rw [hcomb, ← integral_sub hi1 hi2, ← integral_add hi12 hi3]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      exact (hdecomp_U (joinTimeSpatial4 (f y' - s) y')
        (hmem_U y' hy_ball s ⟨hs.1.le, hs.2.le⟩) a b c d lam).symm
    · simp [image_eq_zero_of_notMem_tsupport hy']
  -- Step 6: Sum I_term over a, b, c, d, lam : Fin 4 and match shiftedCurvatureIntegral4
  have hsum5_lp : MemLp
      (fun τ : ℝ => ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ lam : Fin 4,
        I_term a b c d lam τ)
      (ENNReal.ofReal p) μ_τ :=
    memLp_finsetSum Finset.univ fun a _ =>
      memLp_finsetSum Finset.univ fun b _ =>
        memLp_finsetSum Finset.univ fun c _ =>
          memLp_finsetSum Finset.univ fun d _ =>
            memLp_finsetSum Finset.univ fun lam _ => hI_term_lp a b c d lam
  refine (memLp_congr_ae ?_).mp hsum5_lp
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  unfold shiftedCurvatureIntegral4 loweredRiemann4
  have hmem_U : ∀ y' ∈ Metric.ball (0 : Vec3) r, ∀ s ∈ Set.Icc τ τ₀,
      joinTimeSpatial4 (f y' - s) y' ∈ U_col := by
    intro y' hy' s hs
    refine ⟨by simpa using hy', ?_, ?_⟩
    · simp; linarith [hs.1, hs.2, hτ.1, hτ.2, hτ₀]
    · simp; linarith [hs.1, hτ.1]
  have hterm_cont : ∀ a b c d lam : Fin 4,
      ContinuousOn (fun z : Vec4 => T_test z a b c d * (g_chart z d lam * riemann4 g_chart z lam c a b))
        U_col :=
    fun a b c d lam =>
      (hT_c1 a b c d).continuousOn.mul
        ((hg_smooth d lam).continuousOn.mul
          (contDiffOn_riemann4 hU_open hg_smooth hdet_ne lam c a b).continuousOn)
  have houter_term_int : ∀ a b c d lam : Fin 4,
      Integrable (fun y' : Vec3 => χ y' *
        (∫ s in Set.Ioo τ τ₀,
          T_test (joinTimeSpatial4 (f y' - s) y') a b c d *
            (g_chart (joinTimeSpatial4 (f y' - s) y') d lam *
              riemann4 g_chart (joinTimeSpatial4 (f y' - s) y') lam c a b))) volume := by
    intro a b c d lam
    have hshear : Continuous (fun p_pair : ℝ × Vec3 =>
        joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) :=
      continuous_joinTimeSpatial4.comp
        (((hf.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)
    obtain ⟨MΦ, hMΦ⟩ := (isCompact_Icc.prod hχ_supp).exists_bound_of_continuousOn
      ((hterm_cont a b c d lam).comp hshear.continuousOn fun p_pair hp =>
        hmem_U p_pair.2 (hχ_sub hp.2) p_pair.1 hp.1)
    let BΦ : ℝ := max MΦ 0
    let μ_s : Measure ℝ := volume.restrict (Set.Ioo τ τ₀)
    have hfin_s : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
    let S_open : Set (ℝ × Vec3) := Set.Ioo τ τ₀ ×ˢ Metric.ball (0 : Vec3) r
    have hS_meas : MeasurableSet S_open := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
    have hΦ_ind : AEStronglyMeasurable
        (S_open.indicator fun p_pair : ℝ × Vec3 =>
          T_test (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) a b c d *
            (g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) d lam *
              riemann4 g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) lam c a b))
        (μ_s.prod (volume : Measure Vec3)) := by
      rw [aestronglyMeasurable_indicator_iff hS_meas]
      exact ((hterm_cont a b c d lam).comp hshear.continuousOn fun p_pair hp =>
        hmem_U p_pair.2 hp.2 p_pair.1 ⟨hp.1.1.le, hp.1.2.le⟩).aestronglyMeasurable hS_meas
    have hχ_prod : AEStronglyMeasurable (fun p_pair : ℝ × Vec3 => χ p_pair.2)
        (μ_s.prod (volume : Measure Vec3)) :=
      hχ_smooth.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd
    have hm_prod : AEStronglyMeasurable
        (fun p_pair : ℝ × Vec3 => χ p_pair.2 *
          (T_test (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) a b c d *
            (g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) d lam *
              riemann4 g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) lam c a b)))
        (μ_s.prod (volume : Measure Vec3)) := by
      refine (hχ_prod.mul hΦ_ind).congr ?_
      have hae_s : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
          p_pair.1 ∈ Set.Ioo τ τ₀ :=
        (MeasureTheory.Measure.quasiMeasurePreserving_fst
          (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae_s] with p_pair hp1
      by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
      · have hpS : p_pair ∈ S_open := ⟨hp1, hp2⟩
        simp [Set.indicator_of_mem hpS]
      · simp [image_eq_zero_of_notMem_tsupport (fun hts => hp2 (hχ_sub hts))]
    have hdom : Integrable
        (fun p_pair : ℝ × Vec3 =>
          (1 : ℝ) * (tsupport χ).indicator (fun _ => Cχ * BΦ) p_pair.2)
        (μ_s.prod (volume : Measure Vec3)) := by
      have h1_s : Integrable (fun _ : ℝ => (1 : ℝ)) μ_s := integrable_const (1 : ℝ)
      have h2_χ : Integrable ((tsupport χ).indicator (fun _ : Vec3 => Cχ * BΦ)) volume := by
        rw [integrable_indicator_iff (isClosed_tsupport χ).measurableSet]
        have hfin_χ : IsFiniteMeasure (volume.restrict (tsupport χ)) :=
          ⟨by simp [hχ_supp.measure_lt_top]⟩
        exact integrable_const (Cχ * BΦ)
      exact h1_s.mul_prod h2_χ
    have hint_prod : Integrable
        (fun p_pair : ℝ × Vec3 => χ p_pair.2 *
          (T_test (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) a b c d *
            (g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) d lam *
              riemann4 g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) lam c a b)))
        (μ_s.prod (volume : Measure Vec3)) := by
      refine hdom.mono' hm_prod ?_
      have hae_s : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
          p_pair.1 ∈ Set.Ioo τ τ₀ :=
        (MeasureTheory.Measure.quasiMeasurePreserving_fst
          (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae_s] with p_pair hp1
      simp only [one_mul, Real.norm_eq_abs, abs_mul]
      by_cases hp_ts : p_pair.2 ∈ tsupport χ
      · rw [Set.indicator_of_mem hp_ts]
        have hΦ_le :
            |T_test (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) a b c d| *
              (|g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) d lam| *
                |riemann4 g_chart (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) lam c a b|) ≤
            BΦ := by
          have := hMΦ p_pair ⟨⟨hp1.1.le, hp1.2.le⟩, hp_ts⟩
          dsimp only [Function.comp_apply] at this
          rw [Real.norm_eq_abs, abs_mul, abs_mul] at this
          exact le_trans this (le_max_left MΦ 0)
        exact mul_le_mul (hχ_bd p_pair.2).1 hΦ_le (by positivity) (le_max_right Mχ 0)
      · simp [Set.indicator_of_notMem hp_ts, image_eq_zero_of_notMem_tsupport hp_ts]
    have hright := (integrable_swap_iff.mpr hint_prod).integral_prod_left
    refine hright.congr (Eventually.of_forall fun y' => ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [integral_const_mul]
  -- Pull the 5 Finset sums inside ∫ y' and inside ∫ s in Ioo τ τ₀
  dsimp only [I_term]
  simp_rw [← integral_finsetSum Finset.univ fun lam _ => houter_term_int _ _ _ _ lam]
  simp_rw [← integral_finsetSum Finset.univ fun d _ =>
    integrable_finsetSum Finset.univ fun lam _ => houter_term_int _ _ _ d lam]
  simp_rw [← integral_finsetSum Finset.univ fun c _ =>
    integrable_finsetSum Finset.univ fun d _ =>
      integrable_finsetSum Finset.univ fun lam _ => houter_term_int _ _ c d lam]
  simp_rw [← integral_finsetSum Finset.univ fun b _ =>
    integrable_finsetSum Finset.univ fun c _ =>
      integrable_finsetSum Finset.univ fun d _ =>
        integrable_finsetSum Finset.univ fun lam _ => houter_term_int _ b c d lam]
  rw [← integral_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ =>
      integrable_finsetSum Finset.univ fun c _ =>
        integrable_finsetSum Finset.univ fun d _ =>
          integrable_finsetSum Finset.univ fun lam _ => houter_term_int a b c d lam]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  by_cases hy' : y' ∈ tsupport χ
  · have hy_ball : y' ∈ Metric.ball (0 : Vec3) r := hχ_sub hy'
    have hpath_cont : Continuous (fun s : ℝ => joinTimeSpatial4 (f y' - s) y') :=
      continuous_joinTimeSpatial4.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hs_int : ∀ a b c d lam : Fin 4,
        IntegrableOn (fun s : ℝ =>
          T_test (joinTimeSpatial4 (f y' - s) y') a b c d *
            (g_chart (joinTimeSpatial4 (f y' - s) y') d lam *
              riemann4 g_chart (joinTimeSpatial4 (f y' - s) y') lam c a b))
          (Set.Ioo τ τ₀) volume := by
      intro a b c d lam
      exact (((hterm_cont a b c d lam).comp hpath_cont.continuousOn fun s hs =>
        hmem_U y' hy_ball s hs).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [← integral_finsetSum Finset.univ fun lam _ => hs_int _ _ _ _ lam]
    simp_rw [← integral_finsetSum Finset.univ fun d _ =>
      integrable_finsetSum Finset.univ fun lam _ => hs_int _ _ _ d lam]
    simp_rw [← integral_finsetSum Finset.univ fun c _ =>
      integrable_finsetSum Finset.univ fun d _ =>
        integrable_finsetSum Finset.univ fun lam _ => hs_int _ _ c d lam]
    simp_rw [← integral_finsetSum Finset.univ fun b _ =>
      integrable_finsetSum Finset.univ fun c _ =>
        integrable_finsetSum Finset.univ fun d _ =>
          integrable_finsetSum Finset.univ fun lam _ => hs_int _ b c d lam]
    rw [← integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ =>
        integrable_finsetSum Finset.univ fun c _ =>
          integrable_finsetSum Finset.univ fun d _ =>
            integrable_finsetSum Finset.univ fun lam _ => hs_int a b c d lam]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    simp_rw [Finset.mul_sum]
  · simp [image_eq_zero_of_notMem_tsupport hy']

end TruthMines.StrongCosmicCensorship
