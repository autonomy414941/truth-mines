import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TruthMines.RealGrothendieckConstant.TensorFeatureTransfer

/-!
# Sheppard's Hyperplane Rounding Law and Multi-Stream Gaussian Sign Realizability

This module establishes two foundational measure-theoretic realization results for real
Grothendieck rounding schemes:

1. **Universal Bivariate Gaussian Inner-Product Projection**
   (`map_inner_pair_stdGaussian_eq_bivarStdGaussian`):
   For any finite-dimensional Euclidean space `EuclideanSpace ℝ ι` and unit vectors `u, v`,
   the joint pushforward of `stdGaussian (EuclideanSpace ℝ ι)` under
   `ω ↦ (⟪u, ω⟫, ⟪v, ω⟫)` equals `bivarStdGaussian ⟪u, v⟫` (for all `⟪u, v⟫ ∈ [-1, 1]`,
   including the degenerate boundary `⟪u, v⟫ = ±1`).

2. **Multi-Stream Preprocessed Gaussian Sign Realizability**
   (`isSignRealizableKernel_preprocessedMultiGaussianSign`):
   Combining one preprocessed primary Gaussian stream (`⟪u_i, ω₀⟫`, `⟪v_j, ω₀⟫` with correlation
   `P(⟪x_i, y_j⟫)`) and `mAux` independent reflected auxiliary Gaussian streams
   (`⟪x_i, ω_r⟫`, `⟪-y_j, ω_r⟫` with correlation `-⟪x_i, y_j⟫`) yields a sign-realizable scalar
   correlation kernel for every Borel-measurable threshold shift `Φ : (Fin mAux → ℝ) → ℝ`.
   This directly covers both 1D hyperplane rounding (`mAux = 0`, `Φ = 0`) and Ren/Peng's
   five-variable odd sign rounding (`mAux = 4`, `Φ x = U (∑ r, B (x r))`) composed with
   cubic preprocessors.

3. **Sheppard's Hyperplane Correlation Theorem**
   (`integral_realSign_bivarStdGaussian`, `isSignRealizableKernel_two_div_pi_mul_arcsin`):
   For every `t ∈ [-1, 1]`,
   `∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t) = (2 / π) * Real.arcsin t`,
   hence `t ↦ (2 / π) * Real.arcsin t` is a sign-realizable kernel.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal RealInnerProductSpace

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## Measurable Sign Function on `ℝ` -/

/-- Exact real sign map taking values in `{-1, 0, 1}`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

@[simp]
lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

lemma realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

lemma realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnp : ¬(0 < x) := not_lt.mpr (le_of_lt hx)
  simp [realSign, hnp, hx]

@[simp]
lemma realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx)]; ring
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

lemma abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  dsimp [realSign]
  split_ifs <;> norm_num

lemma abs_mul_realSign_le_one (a b : ℝ) : |realSign a * realSign b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_realSign_le_one a, abs_realSign_le_one b,
    abs_nonneg (realSign a), abs_nonneg (realSign b)]

lemma realSign_mul_self_of_ne_zero {x : ℝ} (hx : x ≠ 0) : realSign x * realSign x = 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [realSign_of_neg hlt]; norm_num
  · rw [realSign_of_pos hgt]; norm_num

lemma realSign_mul_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : realSign (r * x) = realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_neg (mul_neg_of_pos_of_neg hr hx)]
  · simp
  · rw [realSign_of_pos hx, realSign_of_pos (mul_pos hr hx)]

@[fun_prop]
lemma measurable_realSign : Measurable realSign := by
  unfold realSign
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-! ## Standard Bivariate Gaussian Correlation Measure and Inner-Product Projection -/

/-- Cholesky correlation shear mapping independent standard normals `(z₁, z₂)` to a standard
bivariate normal pair with correlation `t ∈ [-1, 1]`. -/
def bivarShear (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, t * z.1 + √(1 - t ^ 2) * z.2)

@[fun_prop]
lemma measurable_bivarShear (t : ℝ) : Measurable (bivarShear t) := by
  unfold bivarShear
  fun_prop

/-- Standard bivariate Gaussian measure on `ℝ × ℝ` with marginal variances `1` and correlation
parameter `t`. Valid and a probability measure for all `t ∈ [-1, 1]`, including `t = ±1`. -/
def bivarStdGaussian (t : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (bivarShear t)

instance isProbabilityMeasure_bivarStdGaussian (t : ℝ) :
    IsProbabilityMeasure (bivarStdGaussian t) := by
  unfold bivarStdGaussian
  exact (Measure.isProbabilityMeasure_map_iff (measurable_bivarShear t).aemeasurable).mpr
    inferInstance

private lemma measurable_inner_const {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    Measurable (fun ω : EuclideanSpace ℝ ι => ⟪u, ω⟫) :=
  (innerSL ℝ u).continuous.measurable

private lemma measurable_inner_pair {ι : Type*} [Fintype ι] (u w : EuclideanSpace ℝ ι) :
    Measurable (fun ω : EuclideanSpace ℝ ι => (⟪u, ω⟫, ⟪w, ω⟫)) :=
  (measurable_inner_const u).prodMk (measurable_inner_const w)

lemma map_inner_stdGaussian_eq_gaussianReal {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun ω => ⟪u, ω⟫) = gaussianReal 0 1 := by
  let E := EuclideanSpace ℝ ι
  let L : StrongDual ℝ E := innerSL ℝ u
  have hlaw : HasGaussianLaw (fun ω : E => L ω) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun L
  have hmean : (stdGaussian E)[fun ω : E => L ω] = 0 :=
    integral_strongDual_stdGaussian L
  have hvar : Var[fun ω : E => ⟪u, ω⟫; stdGaussian E] = 1 := by
    rw [← covarianceBilin_self IsGaussian.memLp_two_id u, covarianceBilin_stdGaussian,
      innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq, hu, one_pow]
  have hmap := hlaw.map_eq_gaussianReal
  change (stdGaussian E).map (fun ω : E => ⟪u, ω⟫) =
    gaussianReal ((stdGaussian E)[fun ω : E => L ω])
      (Var[fun ω : E => ⟪u, ω⟫; stdGaussian E]).toNNReal at hmap
  rw [hmean, hvar] at hmap
  simpa using hmap

lemma map_orthogonal_inner_pair_stdGaussian {ι : Type*} [Fintype ι]
    (u w : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = 0) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun ω => (⟪u, ω⟫, ⟪w, ω⟫)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let E := EuclideanSpace ℝ ι
  let L : E →L[ℝ] ℝ × ℝ := (innerSL ℝ u).prod (innerSL ℝ w)
  have hlaw : HasGaussianLaw (fun ω : E => (⟪u, ω⟫, ⟪w, ω⟫)) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun L
  have hcov : cov[fun ω : E => ⟪u, ω⟫, fun ω : E => ⟪w, ω⟫; stdGaussian E] = 0 := by
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id u w,
      covarianceBilin_stdGaussian, innerSL_apply_apply ℝ, huw]
  have hindep : IndepFun (fun ω : E => ⟪u, ω⟫) (fun ω : E => ⟪w, ω⟫) (stdGaussian E) :=
    hlaw.indepFun_of_covariance_eq_zero hcov
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_inner_const u).aemeasurable
    (measurable_inner_const w).aemeasurable).mp hindep
  dsimp [E] at hprod
  rw [hprod, map_inner_stdGaussian_eq_gaussianReal u hu,
    map_inner_stdGaussian_eq_gaussianReal w hw]

/-- **Universal Bivariate Gaussian Inner-Product Projection**: for any two unit vectors
`u, v ∈ EuclideanSpace ℝ ι`, the joint distribution of `(⟪u, ω⟫, ⟪v, ω⟫)` under
`stdGaussian (EuclideanSpace ℝ ι)` is `bivarStdGaussian ⟪u, v⟫`. -/
theorem map_inner_pair_stdGaussian_eq_bivarStdGaussian {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun ω => (⟪u, ω⟫, ⟪v, ω⟫)) =
      bivarStdGaussian ⟪u, v⟫ := by
  set t : ℝ := ⟪u, v⟫
  have habs : |t| ≤ 1 := by
    calc
      |t| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  rcases lt_or_eq_of_le habs with hlt | heq
  · have h1 : 0 < 1 - t ^ 2 := by
      have hsq : t ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      linarith
    set s : ℝ := √(1 - t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1)
    let w : EuclideanSpace ℝ ι := s⁻¹ • (v - t • u)
    have huw : ⟪u, w⟫ = 0 := by
      dsimp [w]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
      change s⁻¹ * (t - t * 1 ^ 2) = 0
      ring
    have hw : ‖w‖ = 1 := by
      have hw_sq : ‖w‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [w]
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm u v,
          real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u, hu, hv]
        change s⁻¹ * (s⁻¹ * (1 ^ 2 - t * t - (t * t - t * (t * 1 ^ 2)))) = 1
        have hnum : (1 : ℝ) ^ 2 - t * t - (t * t - t * (t * 1 ^ 2)) = s ^ 2 := by
          rw [hs_sq]; ring
        rw [hnum]
        field_simp [hs_ne]
      have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
      nlinarith [sq_nonneg (‖w‖ - 1)]
    have hcomp : (fun ω : EuclideanSpace ℝ ι => (⟪u, ω⟫, ⟪v, ω⟫)) =
        bivarShear t ∘ fun ω => (⟪u, ω⟫, ⟪w, ω⟫) := by
      ext ω
      · rfl
      · dsimp [bivarShear, w]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
        change ⟪v, ω⟫ = t * ⟪u, ω⟫ + s * (s⁻¹ * (⟪v, ω⟫ - t * ⟪u, ω⟫))
        field_simp [hs_ne]
        ring
    rw [hcomp, ← Measure.map_map (measurable_bivarShear t) (measurable_inner_pair u w),
      map_orthogonal_inner_pair_stdGaussian u w hu hw huw]
    rfl
  · rcases eq_or_eq_neg_of_abs_eq heq with ht1 | htm1
    · have hvu_sq : ‖v - u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm u v, real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u,
          hu, hv]
        change (1 : ℝ) ^ 2 - t - (t - 1 ^ 2) = 0
        rw [ht1]; ring
      have hv_eq : v = u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hvu_sq))
      rw [hv_eq, ht1]
      let diagPos : ℝ → ℝ × ℝ := fun x => (x, x)
      have hdiagPos : Measurable diagPos := measurable_id.prodMk measurable_id
      have hshear1 : bivarShear 1 = diagPos ∘ Prod.fst := by
        ext ⟨z₁, z₂⟩ <;> simp [bivarShear, diagPos]
      have hlhs : (fun ω : EuclideanSpace ℝ ι => (⟪u, ω⟫, ⟪u, ω⟫)) =
          diagPos ∘ fun ω => ⟪u, ω⟫ := rfl
      rw [hlhs, ← Measure.map_map hdiagPos (measurable_inner_const u),
        map_inner_stdGaussian_eq_gaussianReal u hu]
      unfold bivarStdGaussian
      rw [hshear1, ← Measure.map_map hdiagPos measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
    · have hvu_sq : ‖v + u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm u v, real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u,
          hu, hv]
        change (1 : ℝ) ^ 2 + t + (t + 1 ^ 2) = 0
        rw [htm1]; ring
      have hv_eq : v = -u :=
        eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hvu_sq))
      rw [hv_eq, htm1]
      let diagNeg : ℝ → ℝ × ℝ := fun x => (x, -x)
      have hdiagNeg : Measurable diagNeg := measurable_id.prodMk measurable_neg
      have hshearm1 : bivarShear (-1) = diagNeg ∘ Prod.fst := by
        ext ⟨z₁, z₂⟩ <;> simp [bivarShear, diagNeg]
      have hlhs : (fun ω : EuclideanSpace ℝ ι => (⟪u, ω⟫, ⟪-u, ω⟫)) =
          diagNeg ∘ fun ω => ⟪u, ω⟫ := by
        ext ω <;> simp [inner_neg_left, diagNeg]
      rw [hlhs, ← Measure.map_map hdiagNeg (measurable_inner_const u),
        map_inner_stdGaussian_eq_gaussianReal u hu]
      unfold bivarStdGaussian
      rw [hshearm1, ← Measure.map_map hdiagNeg measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]

/-! ## Multi-Stream Preprocessed Gaussian Sign Realizability -/

/-- Joint `(1 + mAux)`-stream bivariate standard Gaussian measure with primary correlation `τ`
and `mAux` independent auxiliary pairs each of correlation `σ`. -/
def multiStreamBivarGaussian (mAux : ℕ) (τ σ : ℝ) :
    Measure ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) :=
  (bivarStdGaussian τ).prod (Measure.pi fun _ : Fin mAux => bivarStdGaussian σ)

instance isProbabilityMeasure_multiStreamBivarGaussian (mAux : ℕ) (τ σ : ℝ) :
    IsProbabilityMeasure (multiStreamBivarGaussian mAux τ σ) := by
  unfold multiStreamBivarGaussian
  infer_instance

/-- Scalar correlation kernel produced by applying `realSign (w + Φ x)` to one primary bivariate
Gaussian stream of correlation `τ` and `mAux` independent auxiliary streams of correlation `σ`. -/
def multiGaussianSignKernel {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ) (τ σ : ℝ) : ℝ :=
  ∫ q,
    realSign (q.1.1 + Φ (fun r => (q.2 r).1)) *
      realSign (q.1.2 + Φ (fun r => (q.2 r).2))
    ∂(multiStreamBivarGaussian mAux τ σ)

/-- **Universal Preprocessed Multi-Stream Gaussian Sign Realizability**:
For any Borel-measurable threshold shift `Φ : (Fin mAux → ℝ) → ℝ` and any polynomial preprocessor
`P(t) = ∑_d p_d t^{deg d}` with `∑_d |p_d| ≤ 1`, the kernel
`t ↦ multiGaussianSignKernel Φ (∑_d p_d t^{deg d}) (-t)` is sign-realizable. -/
theorem isSignRealizableKernel_preprocessedMultiGaussianSign
    {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ) (hΦ : Measurable Φ)
    {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ) (hp : ∑ d : Fin D, |p d| ≤ 1) :
    IsSignRealizableKernel
      (fun t => multiGaussianSignKernel Φ (∑ d : Fin D, p d * t ^ deg d) (-t)) := by
  refine isSignRealizableKernel_of_softRounding _ ?_
  intro m n ι _ x y hx hy
  let E₀ := EuclideanSpace ℝ (FeatureIndex ι deg)
  let E := EuclideanSpace ℝ ι
  let Ω := E₀ × (Fin mAux → E)
  let μ : Measure Ω :=
    (stdGaussian E₀).prod (Measure.pi fun _ : Fin mAux => stdGaussian E)
  let u : Fin m → E₀ := fun i => leftFeatureVec deg p (x i)
  let v : Fin n → E₀ := fun j => rightFeatureVec deg p (y j)
  have hu : ∀ i, ‖u i‖ = 1 := fun i => norm_leftFeatureVec deg p hp (hx i)
  have hv : ∀ j, ‖v j‖ = 1 := fun j => norm_rightFeatureVec deg p hp (hy j)
  let f : Fin m → Ω → ℝ := fun i ω =>
    realSign (⟪u i, ω.1⟫ + Φ (fun r => ⟪x i, ω.2 r⟫))
  let g : Fin n → Ω → ℝ := fun j ω =>
    realSign (⟪v j, ω.1⟫ + Φ (fun r => ⟪-y j, ω.2 r⟫))
  have hf_meas : ∀ i, Measurable (f i) := by
    intro i
    refine measurable_realSign.comp (Measurable.add ?_ (hΦ.comp ?_))
    · exact (measurable_inner_const (u i)).comp measurable_fst
    · refine Measurable.of_eval fun r => ?_
      exact (measurable_inner_const (x i)).comp ((measurable_pi_apply r).comp measurable_snd)
  have hg_meas : ∀ j, Measurable (g j) := by
    intro j
    refine measurable_realSign.comp (Measurable.add ?_ (hΦ.comp ?_))
    · exact (measurable_inner_const (v j)).comp measurable_fst
    · refine Measurable.of_eval fun r => ?_
      exact (measurable_inner_const (-y j)).comp ((measurable_pi_apply r).comp measurable_snd)
  refine ⟨Ω, inferInstance, μ, inferInstance, f, g, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω =>
      ⟨fun i => abs_realSign_le_one _, fun j => abs_realSign_le_one _⟩
  · intro i j
    refine Integrable.of_bound ((hf_meas i).mul (hg_meas j)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact abs_mul_realSign_le_one _ _
  · intro i j
    let pair₀ : E₀ → ℝ × ℝ := fun ω₀ => (⟪u i, ω₀⟫, ⟪v j, ω₀⟫)
    let pair₁ : E → ℝ × ℝ := fun ω₁ => (⟪x i, ω₁⟫, ⟪-y j, ω₁⟫)
    have hpair₀_meas : Measurable pair₀ := measurable_inner_pair (u i) (v j)
    have hpair₁_meas : Measurable pair₁ := measurable_inner_pair (x i) (-y j)
    let pairAux : (Fin mAux → E) → (Fin mAux → ℝ × ℝ) := fun ω_aux r => pair₁ (ω_aux r)
    have hpairAux_meas : Measurable pairAux :=
      Measurable.of_eval fun r => hpair₁_meas.comp (measurable_pi_apply r)
    let Ψ : Ω → (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) := Prod.map pair₀ pairAux
    have hΨ_meas : Measurable Ψ := hpair₀_meas.prodMap hpairAux_meas
    have hmap₀ : (stdGaussian E₀).map pair₀ =
        bivarStdGaussian (∑ d : Fin D, p d * ⟪x i, y j⟫ ^ deg d) := by
      have hm := map_inner_pair_stdGaussian_eq_bivarStdGaussian (u i) (v j) (hu i) (hv j)
      have hinner : ⟪u i, v j⟫ = ∑ d : Fin D, p d * ⟪x i, y j⟫ ^ deg d :=
        inner_leftFeatureVec_rightFeatureVec deg p (x i) (y j)
      rwa [hinner] at hm
    have hmap₁ : (stdGaussian E).map pair₁ = bivarStdGaussian (-⟪x i, y j⟫) := by
      have hny : ‖-y j‖ = 1 := by rw [norm_neg, hy j]
      have hm := map_inner_pair_stdGaussian_eq_bivarStdGaussian (x i) (-y j) (hx i) hny
      have hinner : ⟪x i, -y j⟫ = -⟪x i, y j⟫ := inner_neg_right (x i) (y j)
      rwa [hinner] at hm
    have hmap_pi :
        (Measure.pi fun _ : Fin mAux => stdGaussian E).map pairAux =
          Measure.pi fun _ : Fin mAux => bivarStdGaussian (-⟪x i, y j⟫) := by
      dsimp [pairAux]
      rw [Measure.pi_map_pi (fun _ => hpair₁_meas.aemeasurable)]
      simp only [hmap₁]
    have hmap_Ψ : μ.map Ψ =
        multiStreamBivarGaussian mAux (∑ d : Fin D, p d * ⟪x i, y j⟫ ^ deg d) (-⟪x i, y j⟫) := by
      dsimp [μ, Ψ, multiStreamBivarGaussian]
      rw [← Measure.map_prod_map (stdGaussian E₀)
        (Measure.pi fun _ : Fin mAux => stdGaussian E) hpair₀_meas hpairAux_meas,
        hmap₀, hmap_pi]
    let K : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) → ℝ := fun q =>
      realSign (q.1.1 + Φ (fun r => (q.2 r).1)) *
        realSign (q.1.2 + Φ (fun r => (q.2 r).2))
    have hK_meas : Measurable K := by
      refine (measurable_realSign.comp (Measurable.add ?_ (hΦ.comp ?_))).mul
        (measurable_realSign.comp (Measurable.add ?_ (hΦ.comp ?_)))
      · exact measurable_fst.comp measurable_fst
      · exact Measurable.of_eval fun r =>
          measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd)
      · exact measurable_snd.comp measurable_fst
      · exact Measurable.of_eval fun r =>
          measurable_snd.comp ((measurable_pi_apply r).comp measurable_snd)
    change (∫ ω, K (Ψ ω) ∂μ) =
      ∫ q, K q ∂(multiStreamBivarGaussian mAux
        (∑ d : Fin D, p d * ⟪x i, y j⟫ ^ deg d) (-⟪x i, y j⟫))
    rw [← hmap_Ψ, integral_map hΨ_meas.aemeasurable hK_meas.aestronglyMeasurable]

/-- Direct single-stream (`mAux = 0`, `Φ = 0`) bivariate sign-realizability lemma. -/
theorem isSignRealizableKernel_bivarRealSign :
    IsSignRealizableKernel
      (fun t => ∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t)) := by
  refine isSignRealizableKernel_of_softRounding _ ?_
  intro m n ι _ x y hx hy
  let E := EuclideanSpace ℝ ι
  let f : Fin m → E → ℝ := fun i ω => realSign ⟪x i, ω⟫
  let g : Fin n → E → ℝ := fun j ω => realSign ⟪y j, ω⟫
  have hf : ∀ i, Measurable (f i) :=
    fun i => measurable_realSign.comp (measurable_inner_const (x i))
  have hg : ∀ j, Measurable (g j) :=
    fun j => measurable_realSign.comp (measurable_inner_const (y j))
  refine ⟨E, inferInstance, stdGaussian E, inferInstance, f, g, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω =>
      ⟨fun i => abs_realSign_le_one _, fun j => abs_realSign_le_one _⟩
  · intro i j
    refine Integrable.of_bound ((hf i).mul (hg j)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact abs_mul_realSign_le_one _ _
  · intro i j
    have hmap := map_inner_pair_stdGaussian_eq_bivarStdGaussian (x i) (y j) (hx i) (hy j)
    let K : ℝ × ℝ → ℝ := fun p => realSign p.1 * realSign p.2
    have hK : Measurable K :=
      (measurable_realSign.comp measurable_fst).mul (measurable_realSign.comp measurable_snd)
    have hpair : Measurable (fun ω : E => (⟪x i, ω⟫, ⟪y j, ω⟫)) :=
      measurable_inner_pair (x i) (y j)
    change (∫ ω, K (⟪x i, ω⟫, ⟪y j, ω⟫) ∂(stdGaussian E)) =
      ∫ p, K p ∂(bivarStdGaussian ⟪x i, y j⟫)
    rw [← hmap, integral_map hpair.aemeasurable hK.aestronglyMeasurable]

/-! ## Sheppard's Polar-Coordinate Evaluation `(2 / π) * Real.arcsin t` -/

private lemma integral_gaussianPDFReal_std_eq_one :
    ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 := by
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by simp
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h1
  simpa using h1

private def sheppardRadial (r : ℝ) : ℝ :=
  r * (((√(2 * π))⁻¹) ^ 2 * Real.exp (-r ^ 2 / 2))

private lemma gaussianPDFReal_polar_eq (r θ : ℝ) :
    r * (gaussianPDFReal 0 1 (r * Real.cos θ) * gaussianPDFReal 0 1 (r * Real.sin θ)) =
      sheppardRadial r := by
  dsimp [sheppardRadial, gaussianPDFReal]
  simp only [mul_one, sub_zero]
  have hexp :
      Real.exp (-(r * Real.cos θ) ^ 2 / 2) * Real.exp (-(r * Real.sin θ) ^ 2 / 2) =
        Real.exp (-r ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc
      -(r * Real.cos θ) ^ 2 / 2 + -(r * Real.sin θ) ^ 2 / 2
          = -r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) / 2 := by ring
      _ = -r ^ 2 / 2 := by rw [hcs, mul_one]
  calc
    r * (((√(2 * π))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / 2)) *
        ((√(2 * π))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / 2)))
        = r * (((√(2 * π))⁻¹) ^ 2 *
            (Real.exp (-(r * Real.cos θ) ^ 2 / 2) * Real.exp (-(r * Real.sin θ) ^ 2 / 2))) := by
          ring
    _ = r * (((√(2 * π))⁻¹) ^ 2 * Real.exp (-r ^ 2 / 2)) := by rw [hexp]

private lemma setIntegral_sheppardRadial_eq_inv_two_pi :
    (∫ r in Set.Ioi (0 : ℝ), sheppardRadial r) = (2 * π)⁻¹ := by
  let f₀ : ℝ × ℝ → ℝ := fun z => gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2
  have htot : (∫ z : ℝ × ℝ, f₀ z) = 1 := by
    dsimp [f₀]
    rw [Measure.volume_eq_prod ℝ ℝ,
      integral_prod_mul (gaussianPDFReal 0 1) (gaussianPDFReal 0 1),
      integral_gaussianPDFReal_std_eq_one, mul_one]
  have hpol := integral_comp_polarCoord_symm f₀
  rw [htot] at hpol
  have hcongr :
      (∫ p in polarCoord.target, p.1 • f₀ (polarCoord.symm p)) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π, sheppardRadial p.1 * (1 : ℝ) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet fun p _ => ?_
    dsimp [f₀]
    rw [mul_one, polarCoord_symm_apply]
    exact gaussianPDFReal_polar_eq p.1 p.2
  rw [hcongr] at hpol
  have hprod :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π, sheppardRadial p.1 * (1 : ℝ)) =
        (∫ r in Set.Ioi (0 : ℝ), sheppardRadial r) * ∫ _ in Set.Ioo (-π) π, (1 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact setIntegral_prod_mul sheppardRadial (fun _ : ℝ => (1 : ℝ))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-π) π)
  rw [hprod] at hpol
  have hang : (∫ _ in Set.Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
    ring
  rw [hang] at hpol
  exact eq_inv_of_mul_eq_one_left (by linarith)

private lemma intervalIntegral_eq_const_of_Ioo {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hconst : ∀ θ ∈ Set.Ioo a b, f θ = c) :
    (∫ θ in a..b, f θ) = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ θ in Set.Ioo a b, f θ) = ∫ _ in Set.Ioo a b, c :=
    setIntegral_congr_fun measurableSet_Ioo fun θ hθ => hconst θ hθ
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma setIntegral_sheppardAngular (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < π / 2) :
    (∫ θ in Set.Ioo (-π) π,
      realSign (Real.cos θ) * realSign (Real.sin (θ + α))) = 4 * α := by
  let g : ℝ → ℝ := fun θ => realSign (Real.cos θ) * realSign (Real.sin (θ + α))
  have hg_meas : Measurable g :=
    (measurable_realSign.comp Real.continuous_cos.measurable).mul
      (measurable_realSign.comp (Real.continuous_sin.measurable.comp (measurable_id.add_const α)))
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    refine (IntegrableOn.of_bound (by simp) hg_meas.aestronglyMeasurable 1 ?_).intervalIntegrable
    refine Filter.Eventually.of_forall fun θ => ?_
    exact abs_mul_realSign_le_one _ _
  have hpi : 0 < π := Real.pi_pos
  have hIoo_eq : (∫ θ in Set.Ioo (-π) π, g θ) = ∫ θ in (-π)..π, g θ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  rw [hIoo_eq]
  have hs1 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-π) (-π / 2)) (hg_int (-π / 2) π)).symm
  have hs2 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-π / 2) (-α)) (hg_int (-α) π)).symm
  have hs3 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-α) (π / 2)) (hg_int (π / 2) π)).symm
  have hs4 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_int (π / 2) (π - α)) (hg_int (π - α) π)).symm
  rw [hs1, hs2, hs3, hs4]
  have hi1 : (∫ θ in (-π)..(-π / 2), g θ) = (-π / 2 - (-π)) * 1 := by
    refine intervalIntegral_eq_const_of_Ioo (by linarith) fun θ ⟨h1, h2⟩ => ?_
    have hcos : Real.cos θ < 0 := by
      have hc := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith) (by linarith)
      rwa [Real.cos_neg] at hc
    have hsin : Real.sin (θ + α) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    dsimp [g]; rw [realSign_of_neg hcos, realSign_of_neg hsin]; norm_num
  have hi2 : (∫ θ in (-π / 2)..(-α), g θ) = (-α - (-π / 2)) * (-1) := by
    refine intervalIntegral_eq_const_of_Ioo (by linarith) fun θ ⟨h1, h2⟩ => ?_
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin : Real.sin (θ + α) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    dsimp [g]; rw [realSign_of_pos hcos, realSign_of_neg hsin]; norm_num
  have hi3 : (∫ θ in (-α)..(π / 2), g θ) = (π / 2 - (-α)) * 1 := by
    refine intervalIntegral_eq_const_of_Ioo (by linarith) fun θ ⟨h1, h2⟩ => ?_
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
    have hsin : 0 < Real.sin (θ + α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    dsimp [g]; rw [realSign_of_pos hcos, realSign_of_pos hsin]; norm_num
  have hi4 : (∫ θ in (π / 2)..(π - α), g θ) = (π - α - π / 2) * (-1) := by
    refine intervalIntegral_eq_const_of_Ioo (by linarith) fun θ ⟨h1, h2⟩ => ?_
    have hcos : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
    have hsin : 0 < Real.sin (θ + α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    dsimp [g]; rw [realSign_of_neg hcos, realSign_of_pos hsin]; norm_num
  have hi5 : (∫ θ in (π - α)..π, g θ) = (π - (π - α)) * 1 := by
    refine intervalIntegral_eq_const_of_Ioo (by linarith) fun θ ⟨h1, h2⟩ => ?_
    have hcos : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hsin : Real.sin (θ + α) < 0 := by
      have hsub : Real.sin (θ + α) = -Real.sin (θ + α - π) := by
        have hsplit : θ + α = (θ + α - π) + π := by ring
        conv_lhs => rw [hsplit]
        exact Real.sin_add_pi (θ + α - π)
      rw [hsub, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    dsimp [g]; rw [realSign_of_neg hcos, realSign_of_neg hsin]; norm_num
  rw [hi1, hi2, hi3, hi4, hi5]
  ring

private lemma integrable_pdf_mul_realSignPair (s : ℝ) :
    Integrable
      (fun z : ℝ × ℝ =>
        (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2) *
          (realSign z.1 * realSign (s * z.1 + √(1 - s ^ 2) * z.2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hbase : Integrable
      (fun z : ℝ × ℝ => gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
  have hF : Measurable (fun z : ℝ × ℝ =>
      realSign z.1 * realSign (s * z.1 + √(1 - s ^ 2) * z.2)) :=
    (measurable_realSign.comp measurable_fst).mul
      (measurable_realSign.comp (measurable_snd.comp (measurable_bivarShear s)))
  refine hbase.mono' (hbase.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2 :=
    mul_nonneg (gaussianPDFReal_nonneg 0 1 z.1) (gaussianPDFReal_nonneg 0 1 z.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
  exact mul_le_of_le_one_right hpdf_nn (abs_mul_realSign_le_one _ _)

private lemma integral_bivarStdGaussian_eq_pdf (t : ℝ) :
    (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t)) =
      ∫ z : ℝ × ℝ,
        (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2) *
          (realSign z.1 * realSign (t * z.1 + √(1 - t ^ 2) * z.2)) := by
  let μ := gaussianReal 0 1
  have h1ne : (1 : ℝ≥0) ≠ 0 := by norm_num
  let K : ℝ × ℝ → ℝ := fun p => realSign p.1 * realSign p.2
  have hK : Measurable K :=
    (measurable_realSign.comp measurable_fst).mul (measurable_realSign.comp measurable_snd)
  unfold bivarStdGaussian
  rw [integral_map (measurable_bivarShear t).aemeasurable hK.aestronglyMeasurable]
  let F : ℝ × ℝ → ℝ := fun z => realSign z.1 * realSign (t * z.1 + √(1 - t ^ 2) * z.2)
  have hF_meas : Measurable F := hK.comp (measurable_bivarShear t)
  have hF_int_prod : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun z => ?_
    exact abs_mul_realSign_le_one _ _
  change (∫ z, F z ∂(μ.prod μ)) =
    ∫ z : ℝ × ℝ, (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2) * F z ∂(volume : Measure (ℝ × ℝ))
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod F hF_int_prod,
    integral_prod _ (integrable_pdf_mul_realSignPair t)]
  dsimp [μ]
  rw [integral_gaussianReal_eq_integral_smul h1ne]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, integral_gaussianReal_eq_integral_smul h1ne, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  simp only [smul_eq_mul]
  ring

private lemma integral_realSign_bivarStdGaussian_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t)) =
      (2 / π) * Real.arcsin t := by
  rw [integral_bivarStdGaussian_eq_pdf t, ← integral_comp_polarCoord_symm]
  set α : ℝ := Real.arcsin t
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr ht0
  have hα1 : α < π / 2 := Real.arcsin_lt_pi_div_two.mpr ht1
  have hsinα : Real.sin α = t := Real.sin_arcsin (by linarith) (le_of_lt ht1)
  have hcosα : Real.cos α = √(1 - t ^ 2) := Real.cos_arcsin t
  have hcongr :
      (∫ p in polarCoord.target,
          p.1 • ((gaussianPDFReal 0 1 (polarCoord.symm p).1 *
              gaussianPDFReal 0 1 (polarCoord.symm p).2) *
            (realSign (polarCoord.symm p).1 *
              realSign (t * (polarCoord.symm p).1 + √(1 - t ^ 2) * (polarCoord.symm p).2)))) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          sheppardRadial p.1 *
            (realSign (Real.cos p.2) * realSign (Real.sin (p.2 + α))) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hr : 0 < p.1 := hp.1
    rw [smul_eq_mul, polarCoord_symm_apply, ← mul_assoc, gaussianPDFReal_polar_eq]
    congr 1
    have h1 : realSign (p.1 * Real.cos p.2) = realSign (Real.cos p.2) :=
      realSign_mul_pos hr (Real.cos p.2)
    have hlin :
        t * (p.1 * Real.cos p.2) + √(1 - t ^ 2) * (p.1 * Real.sin p.2) =
          p.1 * Real.sin (p.2 + α) := by
      rw [← hcosα, ← hsinα, Real.sin_add]
      ring
    rw [h1, hlin, realSign_mul_pos hr (Real.sin (p.2 + α))]
  rw [hcongr]
  have hprod :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          sheppardRadial p.1 *
            (realSign (Real.cos p.2) * realSign (Real.sin (p.2 + α)))) =
        (∫ r in Set.Ioi (0 : ℝ), sheppardRadial r) *
          ∫ θ in Set.Ioo (-π) π, realSign (Real.cos θ) * realSign (Real.sin (θ + α)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact setIntegral_prod_mul sheppardRadial
      (fun θ => realSign (Real.cos θ) * realSign (Real.sin (θ + α)))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-π) π)
  rw [hprod, setIntegral_sheppardRadial_eq_inv_two_pi, setIntegral_sheppardAngular α hα0 hα1]
  have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  dsimp [α]
  field_simp [hpi_ne]
  ring

private lemma integral_realSign_bivarStdGaussian_one :
    (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian 1)) =
      (2 / π) * Real.arcsin 1 := by
  let diagPos : ℝ → ℝ × ℝ := fun x => (x, x)
  have hdiagPos : Measurable diagPos := measurable_id.prodMk measurable_id
  have hshear1 : bivarShear 1 = diagPos ∘ Prod.fst := by
    ext ⟨z₁, z₂⟩ <;> simp [bivarShear, diagPos]
  have hbiv1 : bivarStdGaussian 1 = (gaussianReal 0 1).map diagPos := by
    unfold bivarStdGaussian
    rw [hshear1, ← Measure.map_map hdiagPos measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  let K : ℝ × ℝ → ℝ := fun p => realSign p.1 * realSign p.2
  have hK : Measurable K :=
    (measurable_realSign.comp measurable_fst).mul (measurable_realSign.comp measurable_snd)
  change (∫ p, K p ∂(bivarStdGaussian 1)) = (2 / π) * Real.arcsin 1
  rw [hbiv1, integral_map hdiagPos.aemeasurable hK.aestronglyMeasurable]
  have hnull : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hae : (fun x : ℝ => K (diagPos x)) =ᵐ[gaussianReal 0 1] fun _ => (1 : ℝ) := by
    have h0 : (gaussianReal 0 (1 : ℝ≥0)) ({0} : Set ℝ) = 0 :=
      @measure_singleton _ _ _ hnull 0
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    change ¬(realSign x * realSign x = 1) at hx
    by_contra hne
    exact hx (realSign_mul_self_of_ne_zero hne)
  rw [integral_congr_ae hae, integral_const]
  have huniv : (gaussianReal 0 (1 : ℝ≥0)).real Set.univ = 1 := by simp
  rw [huniv, smul_eq_mul, one_mul, Real.arcsin_one]
  have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne]

private lemma integral_realSign_bivarStdGaussian_neg (t : ℝ) :
    (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian (-t))) =
      -(∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t)) := by
  rw [integral_bivarStdGaussian_eq_pdf (-t), integral_bivarStdGaussian_eq_pdf t]
  let F : ℝ → ℝ × ℝ → ℝ := fun s z =>
    (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2) *
      (realSign z.1 * realSign (s * z.1 + √(1 - s ^ 2) * z.2))
  change (∫ z, F (-t) z ∂(volume : Measure (ℝ × ℝ))) =
    -(∫ z, F t z ∂(volume : Measure (ℝ × ℝ)))
  rw [Measure.volume_eq_prod ℝ ℝ,
    integral_prod (F (-t)) (integrable_pdf_mul_realSignPair (-t)),
    integral_prod (F t) (integrable_pdf_mul_realSignPair t),
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_neg_eq_self (fun y => F (-t) (x, y)), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [F]
  have hpdf_even : gaussianPDFReal 0 1 (-y) = gaussianPDFReal 0 1 y := by
    simp [gaussianPDFReal]
  have hsq : (-t) ^ 2 = t ^ 2 := by ring
  have harg : -t * x + √(1 - t ^ 2) * -y = -(t * x + √(1 - t ^ 2) * y) := by ring
  rw [hpdf_even, hsq, harg, realSign_neg]
  ring

/-- **Sheppard's Hyperplane Correlation Law**: for every `t ∈ [-1, 1]`,
`∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t) = (2 / π) * Real.arcsin t`. -/
theorem integral_realSign_bivarStdGaussian (t : ℝ) (ht : |t| ≤ 1) :
    (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian t)) =
      (2 / π) * Real.arcsin t := by
  have hbounds := abs_le.mp ht
  rcases le_or_gt 0 t with ht0 | htneg
  · rcases lt_or_eq_of_le hbounds.2 with ht1 | rfl
    · exact integral_realSign_bivarStdGaussian_nonneg ht0 ht1
    · exact integral_realSign_bivarStdGaussian_one
  · have hpos0 : 0 ≤ -t := by linarith
    have hpos_le : -t ≤ 1 := by linarith
    have hpos :
        (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian (-t))) =
          (2 / π) * Real.arcsin (-t) := by
      rcases lt_or_eq_of_le hpos_le with hlt | heq
      · exact integral_realSign_bivarStdGaussian_nonneg hpos0 hlt
      · rw [heq]; exact integral_realSign_bivarStdGaussian_one
    rw [integral_realSign_bivarStdGaussian_neg t, Real.arcsin_neg] at hpos
    linarith

/-- **Sheppard's Sign-Realizability Theorem**: `(2 / π) * Real.arcsin t` is a sign-realizable
scalar correlation kernel. -/
theorem isSignRealizableKernel_two_div_pi_mul_arcsin :
    IsSignRealizableKernel (fun t => (2 / π) * Real.arcsin t) := by
  intro m n M ι _ x y hx hy
  have hrew :
      (∑ i, ∑ j, M i j * ((2 / π) * Real.arcsin ⟪x i, y j⟫)) =
        ∑ i, ∑ j, M i j * (∫ p, realSign p.1 * realSign p.2 ∂(bivarStdGaussian ⟪x i, y j⟫)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have habs : |⟪x i, y j⟫| ≤ 1 := by
      calc
        |⟪x i, y j⟫| ≤ ‖x i‖ * ‖y j‖ := abs_real_inner_le_norm (x i) (y j)
        _ = 1 := by rw [hx i, hy j, mul_one]
    rw [integral_realSign_bivarStdGaussian ⟪x i, y j⟫ habs]
  rw [hrew]
  exact isSignRealizableKernel_bivarRealSign m n M ι x y hx hy

end

end TruthMines.RealGrothendieckConstant
