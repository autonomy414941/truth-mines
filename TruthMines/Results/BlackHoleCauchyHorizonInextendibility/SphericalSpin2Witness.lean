module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2WitnessWeakDeriv
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2WitnessCurvature
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Assembly of the Sharp `C⁰ ∩ W^{1,1}_loc` (`s = 1`) Spherical Spin-`2` Cauchy-Horizon Witness

Packages `(MWit, gWit, TWit, S2Wit, hS2Wit)` with its Raychaudhuri-balanced double-null collar
`HWit : SphericalSpin2CauchyHorizon4 gWit TWit hS2Wit` and even-reflected ambient extension
`(MExtWit, gExtWit, ιWit)` to prove **Part 3 (`exists_sphericalSpin2_w11_witness`)**:
1. `IsGloballyHyperbolicSpacetime4 gWit TWit` (`isGloballyHyperbolic_gWit`);
2. `IsProperC0W1pLocExtension4 1 gWit gExtWit ιWit` (`isProperC0W11_gExtWit`);
3. `(sphericalComponentFutureBoundary4 gWit TWit HWit gExtWit ιWit).Nonempty`, witnessed at
   `horizonPointExtWit = (0, 2, 0, 0) ∉ Set.range ιWit`.

Note that `(MWit, gWit)` is constructed without imposing the full Einstein vacuum equations
`Ric(g) = 0`, verifying instead the null Ricci-trace cancellation `R₁₁ + R₂₂ = 0` (`R_sub = 0`)
and spin-`2` (`q_exp = 2`) tidal lower bound required by `SphericalSpin2CauchyHorizon4` on
`(-1, 1) × (-δ0Wit, 0) × S²` extending to `(-1, 1) × (-δ0Wit, δ0Wit) × S²`, establishing
non-vacuity and sharpness of the `s > 1` Sobolev exponent threshold `W^{1,1}_loc` (`s = 1`) in
`Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 spatialProj4_joinTimeSpatial4)

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: Elementary `L¹` / `L²` Tail Bounds and Parameterized Screen Smoothness -/

lemma integrable_envWit_neg : Integrable (fun v : ℝ => envWit (-v)) volume := by
  have hint0 : IntegrableOn envWit (Set.Ioo 0 δ0Wit) volume := by
    have h := memLp_envWit_one
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
    exact h
  have hind : (Set.Ioo 0 δ0Wit).indicator envWit = envWit := by
    funext t
    by_cases ht : t ∈ Set.Ioo 0 δ0Wit
    · simp [Set.indicator_of_mem ht]
    · simp [envWit, ht]
  have hint_all : Integrable envWit volume := by
    rw [← hind, integrable_indicator_iff measurableSet_Ioo]
    exact hint0
  exact hint_all.comp_neg

lemma abs_mul_envWit_sq_le {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    |v| * (envWit (-v)) ^ 2 ≤ envWit (-v) := by
  have ht : -v ∈ Set.Ioo 0 δ0Wit := ⟨by linarith, by linarith⟩
  have habs : |v| = -v := abs_of_neg hv_hi
  rw [habs]
  have hw4 : 4 < 1 - Real.log (-v) := by
    simpa [wLogWit] using wLogWit_gt_four hv_lo hv_hi
  have hsq2 : 2 < Real.sqrt (1 - Real.log (-v)) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hprod_le : (-v) * envWit (-v) ≤ 1 := by
    rw [envWit_of_mem ht]
    have hden_ge : 1 ≤ (1 - Real.log (-v)) * Real.sqrt (1 - Real.log (-v)) := by nlinarith
    have hden_pos : 0 < (1 - Real.log (-v)) * Real.sqrt (1 - Real.log (-v)) := by positivity
    have hcancel : (-v) * ((-v) * (1 - Real.log (-v)) * Real.sqrt (1 - Real.log (-v)))⁻¹ =
        ((1 - Real.log (-v)) * Real.sqrt (1 - Real.log (-v)))⁻¹ := by
      field_simp [hv_hi.ne, hden_pos.ne']
    rw [hcancel]
    exact inv_le_one_of_one_le₀ hden_ge
  have henv_nn : 0 ≤ envWit (-v) := envWit_nonneg ht
  calc (-v) * (envWit (-v)) ^ 2
      = ((-v) * envWit (-v)) * envWit (-v) := by ring
    _ ≤ 1 * envWit (-v) := mul_le_mul_of_nonneg_right hprod_le henv_nn
    _ = envWit (-v) := one_mul _

lemma lintegral_inv_sq_Ici_four_lt_top :
    ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal ((1 / s) ^ 2) < ⊤ := by
  have hcover : Set.Ici (4 : ℝ) ⊆ ⋃ n : ℕ, Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5) := by
    intro s hs
    rw [Set.mem_iUnion]
    refine ⟨⌊s - 4⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (sub_nonneg.mpr hs); linarith
    · have := Nat.lt_floor_add_one (s - 4); linarith
  have hblock : ∀ n : ℕ,
      ∫⁻ s in Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5), ENNReal.ofReal ((1 / s) ^ 2) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) := by
    intro n
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hpt : ∀ s ∈ Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5),
        ENNReal.ofReal ((1 / s) ^ 2) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) := by
      intro s hs
      apply ENNReal.ofReal_le_ofReal
      have hs_pos : 0 < s := lt_of_lt_of_le hn4 hs.1
      have hdiff : 1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4) =
          1 / (((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
        field_simp [hn3.ne', hn4.ne']; ring
      rw [hdiff, one_div_pow]
      exact one_div_le_one_div_of_le (mul_pos hn3 hn4) (by nlinarith [hs.1])
    calc ∫⁻ s in Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5), ENNReal.ofReal ((1 / s) ^ 2)
        ≤ ∫⁻ _ in Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5),
            ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) :=
          setLIntegral_mono' measurableSet_Ico hpt
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) *
            volume (Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5)) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) := by
          rw [Real.volume_Ico, show ((n : ℝ) + 5) - ((n : ℝ) + 4) = 1 by ring,
            ENNReal.ofReal_one, mul_one]
  have hsum_le : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4))) ≤
      ENNReal.ofReal (1 / 3 : ℝ) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4) := fun n => by
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hn3 (by linarith))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)]
    apply ENNReal.ofReal_le_ofReal
    have htel : ∀ k : ℕ,
        (∑ n ∈ Finset.range k, (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4))) =
          1 / 3 - 1 / ((k : ℝ) + 3) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
    rw [htel N]
    have hN3 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 3) := by positivity
    linarith
  calc ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal ((1 / s) ^ 2)
      ≤ ∫⁻ s in (⋃ n : ℕ, Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5)),
          ENNReal.ofReal ((1 / s) ^ 2) :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ s in Set.Ico ((n : ℝ) + 4) ((n : ℝ) + 5),
          ENNReal.ofReal ((1 / s) ^ 2) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) :=
        ENNReal.tsum_le_tsum hblock
    _ ≤ ENNReal.ofReal (1 / 3 : ℝ) := hsum_le
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma lintegral_inv_Ici_four_eq_top :
    ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal (1 / s) = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal (1 / s) < ⊤ := lt_top_iff_ne_top.mpr hne
  let I := ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal (1 / s)
  have hblock : ∀ k : ℕ, ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ s in Set.Ico ((4 : ℝ) * 2 ^ k) ((4 : ℝ) * 2 ^ (k + 1)), ENNReal.ofReal (1 / s) := by
    intro k
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpt : ∀ s ∈ Set.Ico ((4 : ℝ) * 2 ^ k) ((4 : ℝ) * 2 ^ (k + 1)),
        ENNReal.ofReal (1 / ((4 : ℝ) * 2 ^ (k + 1))) ≤ ENNReal.ofReal (1 / s) := by
      intro s hs
      apply ENNReal.ofReal_le_ofReal
      have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      exact one_div_le_one_div_of_le hs_pos hs.2.le
    calc ENNReal.ofReal (1 / 2 : ℝ)
        = ENNReal.ofReal (1 / ((4 : ℝ) * 2 ^ (k + 1))) *
            ENNReal.ofReal (((4 : ℝ) * 2 ^ (k + 1)) - ((4 : ℝ) * 2 ^ k)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [pow_succ]; field_simp [hk_pos.ne']; ring
      _ = ∫⁻ _ in Set.Ico ((4 : ℝ) * 2 ^ k) ((4 : ℝ) * 2 ^ (k + 1)),
            ENNReal.ofReal (1 / ((4 : ℝ) * 2 ^ (k + 1))) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
      _ ≤ ∫⁻ s in Set.Ico ((4 : ℝ) * 2 ^ k) ((4 : ℝ) * 2 ^ (k + 1)), ENNReal.ofReal (1 / s) :=
            setLIntegral_mono' measurableSet_Ico hpt
  have hpref : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ s in Set.Ico (4 : ℝ) ((4 : ℝ) * 2 ^ N), ENNReal.ofReal (1 / s) := by
    intro N; induction N with
    | zero => simp
    | succ k ih =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        have hunion : Set.Ico (4 : ℝ) ((4 : ℝ) * 2 ^ (k + 1)) =
            Set.Ico (4 : ℝ) ((4 : ℝ) * 2 ^ k) ∪
              Set.Ico ((4 : ℝ) * 2 ^ k) ((4 : ℝ) * 2 ^ (k + 1)) :=
          (Set.Ico_union_Ico_eq_Ico (by nlinarith) (by nlinarith)).symm
        rw [hunion, lintegral_union measurableSet_Ico Set.Ico_disjoint_Ico_same,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add ih (hblock k)
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) ≤ I := fun N =>
    le_trans (hpref N) (lintegral_mono_set Set.Ico_subset_Ici_self)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * I.toReal)
  have hI_le : (N : ℝ) * (1 / 2 : ℝ) ≤ I.toReal := by
    have h1 := ENNReal.toReal_mono hlt.ne (hbound N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  linarith

/-! ## Section 2: Parameterized Screen Smoothness and `hchart_regularity` -/

def ξChartWit (i : Fin 2) (y : Vec2) : Vec3 :=
  iotaS2Wit ((eChartS2Wit i).symm y)

def VChartWit (i : Fin 2) (A : Fin 2) (y : Vec2) : Vec3 :=
  fderiv ℝ (ξChartWit i) y (EuclideanSpace.single A (1 : ℝ))

lemma contDiffOn_ξChartWit (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ξChartWit i) (eChartS2Wit i).target := by
  intro y hy
  exact (((contMDiff_iotaS2Wit ((eChartS2Wit i).symm y)).comp y
    (contMDiffAt_symm_of_mem_maximalAtlas (eChartS2Wit_mem_maximalAtlas i) hy)).contDiffAt).contDiffWithinAt

lemma contDiffOn_VChartWit (i : Fin 2) (A : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (VChartWit i A) (eChartS2Wit i).target :=
  (((contDiffOn_ξChartWit i).fderiv_of_isOpen (eChartS2Wit i).open_target (by simp)).clm_apply
    contDiffOn_const)

lemma dIotaS2Wit_symm_eq_fderiv (i : Fin 2) {y : Vec2} (hy : y ∈ (eChartS2Wit i).target)
    (w : Vec2) :
    dIotaS2Wit ((eChartS2Wit i).symm y)
      (mfderiv I₂ I₂ (eChartS2Wit i).symm y w) = fderiv ℝ (ξChartWit i) y w := by
  have hc := mfderiv_comp y
    ((contMDiff_iotaS2Wit ((eChartS2Wit i).symm y)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas (eChartS2Wit_mem_maximalAtlas i) hy).mdifferentiableAt
      (by simp))
  rw [mfderiv_eq_fderiv] at hc
  exact (DFunLike.congr_fun hc w).symm

lemma fderiv_ξChartWit_ne_zero (i : Fin 2) {y : Vec2} (hy : y ∈ (eChartS2Wit i).target)
    {w : Vec2} (hw : w ≠ 0) :
    fderiv ℝ (ξChartWit i) y w ≠ 0 := by
  rw [← dIotaS2Wit_symm_eq_fderiv i hy w]
  intro h0
  have hm0 : mfderiv I₂ I₂ (eChartS2Wit i).symm y w = 0 :=
    injective_dIotaS2Wit ((eChartS2Wit i).symm y) (by simpa using h0)
  have he_atlas := eChartS2Wit_mem_maximalAtlas i
  have hc2 := mfderiv_comp y
    ((contMDiffAt_of_mem_maximalAtlas he_atlas ((eChartS2Wit i).map_target hy)).mdifferentiableAt
      (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy).mdifferentiableAt (by simp))
  have hev2 : ((eChartS2Wit i) ∘ (eChartS2Wit i).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(eChartS2Wit i).open_target.mem_nhds hy] with y' hy'
    exact (eChartS2Wit i).right_inv hy'
  have hid2 : mfderiv I₂ I₂ ((eChartS2Wit i) ∘ (eChartS2Wit i).symm) y =
      ContinuousLinearMap.id ℝ Vec2 := by
    rw [hev2.mfderiv_eq]; exact mfderiv_id
  have happ := DFunLike.congr_fun (hc2.symm.trans hid2) w
  change mfderiv I₂ I₂ (eChartS2Wit i) ((eChartS2Wit i).symm y)
    (mfderiv I₂ I₂ (eChartS2Wit i).symm y w) = w at happ
  rw [hm0, map_zero] at happ
  exact hw happ.symm

def bScreenParam (ξ V₁ V₂ : Vec3) (pa : ℝ × ℝ) : ℝ :=
  let q := 1 - (ξ 2) ^ 2
  let p := pa.1
  let a := pa.2
  Real.exp (2 * q ^ 2 * a) *
    (Real.cosh (q * p) * ⟪V₁, V₂⟫ + p * sinhcReal (q * p) * sigmaBilinS2 ξ V₁ V₂)

lemma bScreenParam_eq_bScreenWit (v : ℝ) (ξ V₁ V₂ : Vec3) :
    bScreenParam ξ V₁ V₂ (psiWit v, aLogWit v) = bScreenWit v ξ V₁ V₂ := by
  rw [bScreenWit_apply]
  dsimp [bScreenParam, alphaWit]
  simp only [mul_assoc]

lemma contDiff_bScreenParam :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) =>
        bScreenParam x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hξ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => x.1) := contDiff_fst
  have hV₁ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => x.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hV₂ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => x.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => x.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => x.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have pr : ∀ {f : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) → Vec3} (k : Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x) k) := fun k hf =>
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hf
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => 1 - ((x.1) 2) ^ 2) :=
    contDiff_const.sub ((pr 2 hξ).pow 2)
  have hsig : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => sigmaBilinS2 x.1 x.2.1 x.2.2.1) := by
    have heq : (fun x : Vec3 × Vec3 × Vec3 × (ℝ × ℝ) => sigmaBilinS2 x.1 x.2.1 x.2.2.1) =
        fun x => (x.2.1 2) * (x.2.2.1 2) -
          (-(x.1 1) * (x.2.1 0) + (x.1 0) * (x.2.1 1)) *
          (-(x.1 1) * (x.2.2.1 0) + (x.1 0) * (x.2.2.1 1)) := by
      funext x; simp [sigmaBilinS2_apply, wCrossFunctional_apply]
    rw [heq]
    exact ((pr 2 hV₁).mul (pr 2 hV₂)).sub
      ((((pr 1 hξ).neg.mul (pr 0 hV₁)).add ((pr 0 hξ).mul (pr 1 hV₁))).mul
       (((pr 1 hξ).neg.mul (pr 0 hV₂)).add ((pr 0 hξ).mul (pr 1 hV₂))))
  exact (Real.contDiff_exp.comp ((contDiff_const.mul (hq.pow 2)).mul ha)).mul
    (((Real.contDiff_cosh.comp (hq.mul hp)).mul (contDiff_inner.comp (hV₁.prodMk hV₂))).add
      ((hp.mul (contDiff_sinhcReal.comp (hq.mul hp))).mul hsig))

def ΩChartParam (i : Fin 2) (x : Vec2 × (ℝ × ℝ)) : ℝ :=
  Real.exp ((1 - ((ξChartWit i x.1) 2) ^ 2) ^ 2 * x.2.2)

def γChartParam (i : Fin 2) (A B : Fin 2) (x : Vec2 × (ℝ × ℝ)) : ℝ :=
  bScreenParam (ξChartWit i x.1) (VChartWit i A x.1) (VChartWit i B x.1) x.2

def FχPParam (i : Fin 2) (A B : Fin 2) (x : Vec2 × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-((1 - ((ξChartWit i x.1) 2) ^ 2) ^ 2 * x.2.2)) *
    fderiv ℝ (γChartParam i A B) x ((0 : Vec2), ((1 : ℝ), (0 : ℝ)))

def FχAParam (i : Fin 2) (A B : Fin 2) (x : Vec2 × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-((1 - ((ξChartWit i x.1) 2) ^ 2) ^ 2 * x.2.2)) *
    fderiv ℝ (γChartParam i A B) x ((0 : Vec2), ((0 : ℝ), (1 : ℝ)))

lemma contDiffOn_ΩChartParam (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ΩChartParam i) ((eChartS2Wit i).target ×ˢ Set.univ) := by
  have hξ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => ξChartWit i x.1)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    (contDiffOn_ξChartWit i).comp contDiffOn_fst fun _ hx => hx.1
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => 1 - ((ξChartWit i x.1) 2) ^ 2)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    contDiffOn_const.sub (((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hξ).pow 2)
  exact (Real.contDiff_exp.comp_contDiffOn
    ((hq.pow 2).mul (contDiffOn_snd.comp contDiffOn_snd (Set.mapsTo_univ _ _)))).congr
    fun _ _ => rfl

lemma contDiffOn_γChartParam (i : Fin 2) (A B : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (γChartParam i A B) ((eChartS2Wit i).target ×ˢ Set.univ) := by
  have hξ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => ξChartWit i x.1)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    (contDiffOn_ξChartWit i).comp contDiffOn_fst fun _ hx => hx.1
  have hVA : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => VChartWit i A x.1)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    (contDiffOn_VChartWit i A).comp contDiffOn_fst fun _ hx => hx.1
  have hVB : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => VChartWit i B x.1)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    (contDiffOn_VChartWit i B).comp contDiffOn_fst fun _ hx => hx.1
  exact (contDiff_bScreenParam.comp_contDiffOn
    (hξ.prodMk (hVA.prodMk (hVB.prodMk contDiffOn_snd)))).congr fun _ _ => rfl

lemma contDiffOn_FχP_FχA (i : Fin 2) (A B : Fin 2) :
    ContDiffOn ℝ 1 (FχPParam i A B) ((eChartS2Wit i).target ×ˢ Set.univ) ∧
    ContDiffOn ℝ 1 (FχAParam i A B) ((eChartS2Wit i).target ×ˢ Set.univ) := by
  have hopen : IsOpen ((eChartS2Wit i).target ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    (eChartS2Wit i).open_target.prod isOpen_univ
  have hξ : ContDiffOn ℝ 1 (fun x : Vec2 × (ℝ × ℝ) => ξChartWit i x.1)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    ((contDiffOn_ξChartWit i).of_le (by simp)).comp contDiffOn_fst fun _ hx => hx.1
  have hq : ContDiffOn ℝ 1 (fun x : Vec2 × (ℝ × ℝ) => 1 - ((ξChartWit i x.1) 2) ^ 2)
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    contDiffOn_const.sub (((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hξ).pow 2)
  have hexp : ContDiffOn ℝ 1
      (fun x : Vec2 × (ℝ × ℝ) =>
        (1 / 2 : ℝ) * Real.exp (-((1 - ((ξChartWit i x.1) 2) ^ 2) ^ 2 * x.2.2)))
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      ((hq.pow 2).mul (contDiffOn_snd.comp contDiffOn_snd (Set.mapsTo_univ _ _))).neg)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (γChartParam i A B))
      ((eChartS2Wit i).target ×ˢ Set.univ) :=
    (contDiffOn_γChartParam i A B).fderiv_of_isOpen hopen (by simp)
  exact ⟨(hexp.mul (hfd.clm_apply contDiffOn_const)).congr fun _ _ => rfl,
    (hexp.mul (hfd.clm_apply contDiffOn_const)).congr fun _ _ => rfl⟩

private lemma exists_bound_and_y_fderiv_on_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec2} (hU : IsOpen U) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {F : Vec2 × (ℝ × ℝ) → E} (hF : ContDiffOn ℝ 1 F (U ×ˢ V))
    {K_y : Set Vec2} (hKy : IsCompact K_y) (hKy_sub : K_y ⊆ U)
    {K_pa : Set (ℝ × ℝ)} (hKpa : IsCompact K_pa) (hKpa_sub : K_pa ⊆ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K_y, ∀ pa ∈ K_pa,
      ‖F (y, pa)‖ ≤ M ∧
      ‖fderiv ℝ (fun y' : Vec2 => F (y', pa)) y‖ ≤ M := by
  have hK : IsCompact (K_y ×ˢ K_pa) := hKy.prod hKpa
  have hK_sub : K_y ×ˢ K_pa ⊆ U ×ˢ V := Set.prod_mono hKy_sub hKpa_sub
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  have hF_cont : ContinuousOn (fun x => ‖F x‖) (K_y ×ˢ K_pa) :=
    continuous_norm.comp_continuousOn (hF.continuousOn.mono hK_sub)
  let ι_y : Vec2 →L[ℝ] Vec2 × (ℝ × ℝ) := (ContinuousLinearMap.id ℝ Vec2).prod 0
  have hDF_eq : ∀ y ∈ U, ∀ pa ∈ V,
      fderiv ℝ (fun y' : Vec2 => F (y', pa)) y = (fderiv ℝ F (y, pa)).comp ι_y := by
    intro y hy pa hpa
    have hAt : DifferentiableAt ℝ F (y, pa) :=
      (hF.contDiffAt (hUV.mem_nhds ⟨hy, hpa⟩)).differentiableAt one_ne_zero
    have hemb : HasFDerivAt (fun y' : Vec2 => (y', pa)) ι_y y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const pa y)
    exact (hAt.hasFDerivAt.comp y hemb).fderiv
  have hDF_cont : ContinuousOn (fun x : Vec2 × (ℝ × ℝ) => ‖(fderiv ℝ F x).comp ι_y‖) (K_y ×ˢ K_pa) := by
    have h1 := ((hF.continuousOn_fderiv_of_isOpen hUV le_rfl).mono hK_sub)
    have hcomp_clm : Continuous (fun L : (Vec2 × (ℝ × ℝ)) →L[ℝ] E => ‖L.comp ι_y‖) :=
      continuous_norm.comp
        ((ContinuousLinearMap.compL ℝ Vec2 (Vec2 × (ℝ × ℝ)) E).flip ι_y).continuous
    exact hcomp_clm.comp_continuousOn h1
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hF_cont
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hDF_cont
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun y hy pa hpa => ⟨?_, ?_⟩⟩
  · have h := hM₁ (y, pa) ⟨hy, hpa⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact le_trans h (le_trans (le_max_left M₁ M₂) (le_max_right 0 _))
  · rw [hDF_eq y (hKy_sub hy) pa (hKpa_sub hpa)]
    have h := hM₂ (y, pa) ⟨hy, hpa⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact le_trans h (le_trans (le_max_right M₁ M₂) (le_max_right 0 _))

lemma hflow_bv_vel_ΦWit :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ v_ref ∈ Set.Ioo (-δ0Wit) 0,
      ∀ v ∈ Set.Ioo (-δ0Wit) 0, ∀ ϑ : S2Wit,
        curveVelocity (I := I₂) (fun s => flowBvWit u v_ref s ϑ) v =
          bvCollarWit u v (flowBvWit u v_ref v ϑ) := by
  intro _ _ _ _ v _ ϑ
  dsimp [curveVelocity, flowBvWit, bvCollarWit]
  rw [mfderiv_const]
  rfl

private lemma χ_chart_eq_param (i : Fin 2) (u : ℝ) {v : ℝ}
    (hv_lo : -δ0Wit < v) (hv_hi : v < 0) {y : Vec2} (hy : y ∈ (eChartS2Wit i).target)
    (A B : Fin 2) :
    let ϑ := (eChartS2Wit i).symm y
    let dsymm := mfderiv I₂ I₂ (eChartS2Wit i).symm y
    let wA := dsymm (EuclideanSpace.single A (1 : ℝ))
    let wB := dsymm (EuclideanSpace.single B (1 : ℝ))
    (1 / 2 : ℝ) * (ΩSqCollarWit u v ϑ)⁻¹ * deriv (fun s =>
      let ϑ_s := flowBvWit u v s ϑ
      let dφ := mfderiv I₂ I₂ (flowBvWit u v s) ϑ
      γScreenWit u s ϑ_s (dφ wA) (dφ wB)) v =
    psiWitDeriv1 v * FχPParam i A B (y, (psiWit v, aLogWit v)) +
      aLogWitDeriv1 v * FχAParam i A B (y, (psiWit v, aLogWit v)) := by
  intro ϑ dsymm wA wB
  have hfn : (fun s : ℝ =>
      let ϑ_s := flowBvWit u v s ϑ
      let dφ := mfderiv I₂ I₂ (flowBvWit u v s) ϑ
      γScreenWit u s ϑ_s (dφ wA) (dφ wB)) =
      fun s : ℝ => γChartParam i A B (y, (psiWit s, aLogWit s)) := by
    funext s
    have hid : mfderiv I₂ I₂ (flowBvWit u v s) ϑ =
        ContinuousLinearMap.id ℝ (TangentSpace I₂ ϑ) := mfderiv_id
    dsimp [flowBvWit] at hid ⊢
    rw [hid]
    simp only [ContinuousLinearMap.id_apply, γScreenWit_apply, γChartParam]
    rw [dIotaS2Wit_symm_eq_fderiv i hy (EuclideanSpace.single A (1 : ℝ)),
      dIotaS2Wit_symm_eq_fderiv i hy (EuclideanSpace.single B (1 : ℝ)),
      bScreenParam_eq_bScreenWit]
    rfl
  rw [hfn]
  have hopen : IsOpen ((eChartS2Wit i).target ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    (eChartS2Wit i).open_target.prod isOpen_univ
  have hγ_at : DifferentiableAt ℝ (γChartParam i A B) (y, (psiWit v, aLogWit v)) :=
    (((contDiffOn_γChartParam i A B).contDiffAt
      (hopen.mem_nhds ⟨hy, trivial⟩)).differentiableAt (by simp))
  have hcurve : HasDerivAt (fun s : ℝ => (y, (psiWit s, aLogWit s)))
      ((0 : Vec2), (psiWitDeriv1 v, aLogWitDeriv1 v)) v :=
    (hasDerivAt_const v y).prodMk
      ((hasDerivAt_psiWit hv_lo hv_hi).prodMk (hasDerivAt_aLogWit hv_lo hv_hi))
  have hcomp := hγ_at.hasFDerivAt.comp_hasDerivAt v hcurve
  have hcomp' : HasDerivAt (fun s : ℝ => γChartParam i A B (y, (psiWit s, aLogWit s)))
      (fderiv ℝ (γChartParam i A B) (y, (psiWit v, aLogWit v))
        ((0 : Vec2), (psiWitDeriv1 v, aLogWitDeriv1 v))) v :=
    hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [hcomp'.deriv]
  have hsplit : ((0 : Vec2), (psiWitDeriv1 v, aLogWitDeriv1 v)) =
      psiWitDeriv1 v • ((0 : Vec2), ((1 : ℝ), (0 : ℝ))) +
        aLogWitDeriv1 v • ((0 : Vec2), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hΩ_inv : (ΩSqCollarWit u v ϑ)⁻¹ =
      Real.exp (-((1 - ((ξChartWit i y) 2) ^ 2) ^ 2 * aLogWit v)) := by
    dsimp [ΩSqCollarWit, omegaSqWit, alphaWit, ξChartWit, ϑ]
    rw [Real.exp_neg]
  rw [hΩ_inv]
  dsimp [FχPParam, FχAParam]
  ring

lemma hchart_regularity_ΦWit :
    ∀ (i : Fin 2) (v₁ u₁' u₂' : ℝ) (K_ang : Set Vec2),
      -δ0Wit < v₁ → v₁ < 0 → (-1 : ℝ) < u₁' → u₁' ≤ u₂' → u₂' < 1 →
      IsCompact K_ang → K_ang ⊆ (eChartS2Wit i).target →
      ∃ (c_0 c_γ C_H : ℝ) (h_env : ℝ → ℝ),
        0 < c_0 ∧ 0 < c_γ ∧ 0 < C_H ∧
        ContinuousOn h_env (Set.Ico v₁ 0) ∧
        IntegrableOn h_env (Set.Ico v₁ 0) ∧
        IntegrableOn (fun v => |v| * (h_env v) ^ 2) (Set.Ico v₁ 0) ∧
        (∀ v ∈ Set.Ico v₁ 0, 1 ≤ h_env v) ∧
        let Ω_c : ℝ → ℝ → Vec2 → ℝ := fun u v y => ΩSqCollarWit u v ((eChartS2Wit i).symm y)
        let bv_c : ℝ → ℝ → Vec2 → Vec2 := fun u v y =>
          mfderiv I₂ I₂ (eChartS2Wit i) ((eChartS2Wit i).symm y)
            (bvCollarWit u v ((eChartS2Wit i).symm y))
        let γ_c : ℝ → ℝ → Vec2 → Fin 2 → Fin 2 → ℝ := fun u v y A B =>
          let dsymm := mfderiv I₂ I₂ (eChartS2Wit i).symm y
          γScreenWit u v ((eChartS2Wit i).symm y)
            (dsymm (EuclideanSpace.single A (1 : ℝ)))
            (dsymm (EuclideanSpace.single B (1 : ℝ)))
        let χ_c : ℝ → ℝ → Vec2 → Fin 2 → Fin 2 → ℝ := fun u v y A B =>
          let ϑ := (eChartS2Wit i).symm y
          let dsymm := mfderiv I₂ I₂ (eChartS2Wit i).symm y
          let wA := dsymm (EuclideanSpace.single A (1 : ℝ))
          let wB := dsymm (EuclideanSpace.single B (1 : ℝ))
          (1 / 2 : ℝ) * (ΩSqCollarWit u v ϑ)⁻¹ * deriv (fun s =>
            let ϑ_s := flowBvWit u v s ϑ
            let dφ := mfderiv I₂ I₂ (flowBvWit u v s) ϑ
            γScreenWit u s ϑ_s (dφ wA) (dφ wB)) v
        ∀ v ∈ Set.Ico v₁ 0, ∀ u ∈ Set.Icc u₁' u₂', ∀ y ∈ K_ang,
          c_0 ≤ Ω_c u v y ∧ Ω_c u v y ≤ C_H ∧
          (∀ w : Vec2,
            c_γ * ‖w‖ ^ 2 ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_c u v y A B * w A * w B ∧
            (∑ A : Fin 2, ∑ B : Fin 2, γ_c u v y A B * w A * w B) ≤ C_H * ‖w‖ ^ 2) ∧
          ‖bv_c u v y‖ ≤ C_H ∧
          ‖deriv (fun s_u => bv_c s_u v y) u‖ ≤ C_H ∧
          ‖fderiv ℝ (fun y' : Vec2 => bv_c u v y') y‖ ≤ C_H ∧
          |deriv (fun s_u => Ω_c s_u v y) u| ≤ C_H ∧
          ‖fderiv ℝ (fun y' : Vec2 => Ω_c u v y') y‖ ≤ C_H ∧
          ∀ A B : Fin 2,
            |deriv (fun s_u => γ_c s_u v y A B) u| ≤ C_H ∧
            ‖fderiv ℝ (fun y' : Vec2 => γ_c u v y' A B) y‖ ≤ C_H ∧
            |χ_c u v y A B| ≤ h_env v ∧
            ‖fderiv ℝ (fun y' : Vec2 => χ_c u v y' A B) y‖ ≤ h_env v ∧
            |deriv (fun s_u => χ_c s_u v y A B) u| ≤
              C_H * (1 + ∑ C : Fin 2, ∑ D : Fin 2, |χ_c u v y C D|) := by
  intro i v₁ u₁' u₂' K_ang hv₁_lo hv₁_hi _ _ _ hK_comp hK_sub
  rcases K_ang.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, 1, 1, fun _ => 1, zero_lt_one, zero_lt_one, zero_lt_one,
      continuousOn_const, integrableOn_const (by simp), ?_, fun _ _ => le_rfl, ?_⟩
    · have hcont : ContinuousOn (fun v : ℝ => |v| * (1 : ℝ) ^ 2) (Set.Icc v₁ 0) :=
        continuous_abs.continuousOn.mul continuousOn_const
      exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    · intro _ _ _ _ _ _ _ _ y hy; exact False.elim hy
  · let K_pa : Set (ℝ × ℝ) := Set.Icc (-(1 / 2 : ℝ)) 0 ×ˢ Set.Icc (0 : ℝ) (2048 : ℝ)⁻¹
    have hKpa_comp : IsCompact K_pa := isCompact_Icc.prod isCompact_Icc
    have hpa_mem : ∀ v ∈ Set.Ico v₁ 0, (psiWit v, aLogWit v) ∈ K_pa := fun v hv =>
      ⟨psiWit_bounds (lt_of_lt_of_le hv₁_lo hv.1) hv.2.le,
       aLogWit_bounds (lt_of_lt_of_le hv₁_lo hv.1) hv.2.le⟩
    have hU := (eChartS2Wit i).open_target
    obtain ⟨M_Ω, hM_Ω_nn, hM_Ω⟩ := exists_bound_and_y_fderiv_on_compact hU isOpen_univ
      ((contDiffOn_ΩChartParam i).of_le (by simp)) hK_comp hK_sub hKpa_comp (Set.subset_univ _)
    let F_γ_all : Vec2 × (ℝ × ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun x A B => γChartParam i A B x
    have hγ_cd : ContDiffOn ℝ 1 F_γ_all ((eChartS2Wit i).target ×ˢ Set.univ) :=
      contDiffOn_pi.mpr fun A => contDiffOn_pi.mpr fun B =>
        (contDiffOn_γChartParam i A B).of_le (by simp)
    obtain ⟨M_γ, hM_γ_nn, hM_γ⟩ := exists_bound_and_y_fderiv_on_compact hU isOpen_univ
      hγ_cd hK_comp hK_sub hKpa_comp (Set.subset_univ _)
    let F_χp_all : Vec2 × (ℝ × ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun x A B => FχPParam i A B x
    let F_χa_all : Vec2 × (ℝ × ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun x A B => FχAParam i A B x
    have hχp_cd : ContDiffOn ℝ 1 F_χp_all ((eChartS2Wit i).target ×ˢ Set.univ) :=
      contDiffOn_pi.mpr fun A => contDiffOn_pi.mpr fun B => (contDiffOn_FχP_FχA i A B).1
    have hχa_cd : ContDiffOn ℝ 1 F_χa_all ((eChartS2Wit i).target ×ˢ Set.univ) :=
      contDiffOn_pi.mpr fun A => contDiffOn_pi.mpr fun B => (contDiffOn_FχP_FχA i A B).2
    obtain ⟨M_χp, hM_χp_nn, hM_χp⟩ := exists_bound_and_y_fderiv_on_compact hU isOpen_univ
      hχp_cd hK_comp hK_sub hKpa_comp (Set.subset_univ _)
    obtain ⟨M_χa, hM_χa_nn, hM_χa⟩ := exists_bound_and_y_fderiv_on_compact hU isOpen_univ
      hχa_cd hK_comp hK_sub hKpa_comp (Set.subset_univ _)
    -- Uniform screen metric coercivity and upper bound on `K_ang × sphere 0 1`
    let S₁ : Set Vec2 := Metric.sphere (0 : Vec2) 1
    have hS₁_comp : IsCompact S₁ := isCompact_sphere 0 1
    have hS₁_ne : S₁.Nonempty := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [S₁]⟩
    let q_norm : Vec2 × Vec2 → ℝ := fun p => ‖fderiv ℝ (ξChartWit i) p.1 p.2‖ ^ 2
    have hq_cont : ContinuousOn q_norm (K_ang ×ˢ S₁) := by
      have hdf : ContinuousOn (fun p : Vec2 × Vec2 => fderiv ℝ (ξChartWit i) p.1 p.2)
          ((eChartS2Wit i).target ×ˢ Set.univ) :=
        (((contDiffOn_ξChartWit i).continuousOn_fderiv_of_isOpen hU (by simp)).comp
          continuousOn_fst fun _ hp => hp.1).clm_apply continuousOn_snd
      exact (continuous_norm.pow 2).comp_continuousOn
        (hdf.mono (Set.prod_mono hK_sub (Set.subset_univ _)))
    obtain ⟨p_min, hp_min_mem, hp_min⟩ := (hK_comp.prod hS₁_comp).exists_isMinOn
      (hK_ne.prod hS₁_ne) hq_cont
    obtain ⟨M_w, hM_w_bound⟩ := (hK_comp.prod hS₁_comp).exists_bound_of_continuousOn hq_cont
    have hm_pos : 0 < q_norm p_min := by
      have hp2_ne : p_min.2 ≠ 0 := by
        intro h0; have := hp_min_mem.2; simp [S₁, h0] at this
      exact sq_pos_of_pos (norm_pos_iff.mpr
        (fderiv_ξChartWit_ne_zero i (hK_sub hp_min_mem.1) hp2_ne))
    have hMw_pos : 0 < max 1 M_w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hnorm_bounds : ∀ y ∈ K_ang, ∀ w : Vec2,
        q_norm p_min * ‖w‖ ^ 2 ≤ ‖fderiv ℝ (ξChartWit i) y w‖ ^ 2 ∧
        ‖fderiv ℝ (ξChartWit i) y w‖ ^ 2 ≤ (max 1 M_w) * ‖w‖ ^ 2 := by
      intro y hy w
      by_cases hw : w = 0
      · simp [hw]
      · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u_w : Vec2 := ‖w‖⁻¹ • w
        have hu_mem : u_w ∈ S₁ := by
          simp [S₁, u_w, norm_smul, inv_mul_cancel₀ hnw_pos.ne']
        have hmin_u : q_norm p_min ≤ q_norm (y, u_w) := hp_min ⟨hy, hu_mem⟩
        have hmax_u : q_norm (y, u_w) ≤ max 1 M_w := by
          have h := hM_w_bound (y, u_w) ⟨hy, hu_mem⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
          exact le_trans h (le_max_right 1 M_w)
        have hscale : ‖fderiv ℝ (ξChartWit i) y w‖ ^ 2 = q_norm (y, u_w) * ‖w‖ ^ 2 := by
          have hw_eq : w = ‖w‖ • u_w := by
            dsimp [u_w]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
          conv_lhs => rw [hw_eq]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnw_pos]
          dsimp [q_norm]; ring
        rw [hscale]
        exact ⟨mul_le_mul_of_nonneg_right hmin_u (sq_nonneg _),
          mul_le_mul_of_nonneg_right hmax_u (sq_nonneg _)⟩
    let M_χ : ℝ := M_χp + M_χa
    have hM_χ_nn : 0 ≤ M_χ := add_nonneg hM_χp_nn hM_χa_nn
    let h_env : ℝ → ℝ := fun v => 1 + M_χ * envWit (-v)
    let C_H : ℝ := max 2 (max M_Ω (max M_γ (2 * max 1 M_w)))
    refine ⟨1 / 2, q_norm p_min / 2, C_H, h_env, by norm_num, half_pos hm_pos,
      lt_of_lt_of_le (by norm_num) (le_max_left 2 _), ?_, ?_, ?_, ?_, ?_⟩
    · -- `ContinuousOn h_env (Set.Ico v₁ 0)`
      have hneg_sub : Set.MapsTo Neg.neg (Set.Ico v₁ 0) (Set.Ioo 0 δ0Wit) :=
        fun v hv => ⟨by linarith [hv.2], by linarith [hv.1, hv₁_lo]⟩
      exact continuousOn_const.add
        (continuousOn_const.mul (continuousOn_envWit.comp continuous_neg.continuousOn hneg_sub))
    · -- `IntegrableOn h_env (Set.Ico v₁ 0)`
      exact (integrableOn_const (by simp)).add
        ((integrable_envWit_neg.const_mul M_χ).integrableOn)
    · -- `IntegrableOn (fun v => |v| * (h_env v) ^ 2) (Set.Ico v₁ 0)`
      have hdom : IntegrableOn (fun v : ℝ => 2 * |v| + 2 * M_χ ^ 2 * envWit (-v))
          (Set.Ico v₁ 0) volume := by
        have h1 : IntegrableOn (fun v : ℝ => 2 * |v|) (Set.Ico v₁ 0) volume :=
          ((continuous_const.mul continuous_abs).continuousOn.integrableOn_Icc).mono_set
            Set.Ico_subset_Icc_self
        exact h1.add ((integrable_envWit_neg.const_mul (2 * M_χ ^ 2)).integrableOn)
      have hmeas : AEStronglyMeasurable (fun v : ℝ => |v| * (h_env v) ^ 2)
          (volume.restrict (Set.Ico v₁ 0)) :=
        (measurable_id.norm.mul
          ((measurable_const.add (measurable_const.mul
            (measurable_envWit.comp measurable_neg))).pow_const 2)).aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Filter.Eventually.of_forall fun v hv => ?_
      have hv_lo : -δ0Wit < v := lt_of_lt_of_le hv₁_lo hv.1
      have hsq_le : (h_env v) ^ 2 ≤ 2 + 2 * M_χ ^ 2 * (envWit (-v)) ^ 2 := by
        dsimp [h_env]
        nlinarith [sq_nonneg (1 - M_χ * envWit (-v))]
      have habs_nn : 0 ≤ |v| := abs_nonneg v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg habs_nn (sq_nonneg _))]
      calc |v| * (h_env v) ^ 2
          ≤ |v| * (2 + 2 * M_χ ^ 2 * (envWit (-v)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le habs_nn
        _ = 2 * |v| + 2 * M_χ ^ 2 * (|v| * (envWit (-v)) ^ 2) := by ring
        _ ≤ 2 * |v| + 2 * M_χ ^ 2 * envWit (-v) := by
            have := abs_mul_envWit_sq_le hv_lo hv.2
            nlinarith [sq_nonneg M_χ]
    · -- `1 ≤ h_env v`
      intro v _
      dsimp [h_env]
      linarith [mul_nonneg hM_χ_nn (envWit_nonneg_all (-v))]
    · -- Pointwise bounds on `Ω_c`, `γ_c`, `bv_c`, `χ_c`
      intro Ω_c bv_c γ_c χ_c v hv u _ y hy
      have hv_lo : -δ0Wit < v := lt_of_lt_of_le hv₁_lo hv.1
      have hy_tgt : y ∈ (eChartS2Wit i).target := hK_sub hy
      have hpa := hpa_mem v hv
      have hC2 : (2 : ℝ) ≤ C_H := le_max_left 2 _
      have hCMΩ : M_Ω ≤ C_H := le_trans (le_max_left M_Ω _) (le_max_right 2 _)
      have hCMγ : M_γ ≤ C_H :=
        le_trans (le_max_left M_γ _) (le_trans (le_max_right M_Ω _) (le_max_right 2 _))
      have hCMw : 2 * max 1 M_w ≤ C_H :=
        le_trans (le_max_right M_γ _) (le_trans (le_max_right M_Ω _) (le_max_right 2 _))
      have hCH_nn : 0 ≤ C_H := by linarith
      have hbv_zero : ∀ u' v' y', bv_c u' v' y' = 0 := fun _ _ _ => by
        simp [bv_c, bvCollarWit]
      have hΩ_bounds := omegaSqWit_bounds hv_lo hv.2.le ((eChartS2Wit i).symm y).2
      have hΩ_eq_param : ∀ y' : Vec2, Ω_c u v y' = ΩChartParam i (y', (psiWit v, aLogWit v)) :=
        fun _ => rfl
      refine ⟨le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) hΩ_bounds.1,
        le_trans hΩ_bounds.2 hC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `γ_c` quadratic form bounds
        intro w
        have hsum_eq : (∑ A : Fin 2, ∑ B : Fin 2, γ_c u v y A B * w A * w B) =
            bScreenWit v (ξChartWit i y)
              (fderiv ℝ (ξChartWit i) y w) (fderiv ℝ (ξChartWit i) y w) := by
          have hw_decomp : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
              w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
            ext k; fin_cases k <;> simp [EuclideanSpace.single]
          conv_rhs => rw [hw_decomp]
          simp only [Fin.sum_univ_two, γ_c, γScreenWit_apply,
            dIotaS2Wit_symm_eq_fderiv i hy_tgt, map_add, map_smul, add_apply, smul_apply,
            smul_eq_mul, ξChartWit]
          ring
        rw [hsum_eq]
        have hperp : ⟪ξChartWit i y, fderiv ℝ (ξChartWit i) y w⟫ = 0 := by
          rw [← dIotaS2Wit_symm_eq_fderiv i hy_tgt w]
          exact inner_iotaS2Wit_dIotaS2Wit_self ((eChartS2Wit i).symm y) _
        have hquad : (1 / 2 : ℝ) * ‖fderiv ℝ (ξChartWit i) y w‖ ^ 2 ≤
              bScreenWit v (ξChartWit i y)
                (fderiv ℝ (ξChartWit i) y w) (fderiv ℝ (ξChartWit i) y w) ∧
            bScreenWit v (ξChartWit i y)
                (fderiv ℝ (ξChartWit i) y w) (fderiv ℝ (ξChartWit i) y w) ≤
              2 * ‖fderiv ℝ (ξChartWit i) y w‖ ^ 2 :=
          bScreenWit_quad_bounds hv_lo hv.2.le ((eChartS2Wit i).symm y).2 hperp
        have hn_b := hnorm_bounds y hy w
        refine ⟨?_, ?_⟩
        · nlinarith [hquad.1, hn_b.1]
        · have h1 : 2 * ‖fderiv ℝ (ξChartWit i) y w‖ ^ 2 ≤ (2 * max 1 M_w) * ‖w‖ ^ 2 := by
            nlinarith [hn_b.2]
          exact le_trans hquad.2 (le_trans h1 (mul_le_mul_of_nonneg_right hCMw (sq_nonneg _)))
      · rw [hbv_zero]; simpa using hCH_nn
      · simp only [hbv_zero, deriv_const]; simpa using hCH_nn
      · have : (fun y' => bv_c u v y') = fun _ => (0 : Vec2) := funext (hbv_zero u v)
        rw [this, fderiv_const_apply]; simpa using hCH_nn
      · have : (fun s_u => Ω_c s_u v y) = fun _ => Ω_c 0 v y := funext fun _ => rfl
        rw [this, deriv_const, abs_zero]; exact hCH_nn
      · have : (fun y' => Ω_c u v y') = fun y' => ΩChartParam i (y', (psiWit v, aLogWit v)) :=
          funext hΩ_eq_param
        rw [this]
        exact le_trans (hM_Ω y hy _ hpa).2 hCMΩ
      · intro A B
        have hγ_eq_ev : (fun y' => γ_c u v y' A B) =ᶠ[𝓝 y]
            fun y' => F_γ_all (y', (psiWit v, aLogWit v)) A B := by
          filter_upwards [hU.mem_nhds hy_tgt] with y' hy'
          dsimp [γ_c, F_γ_all, γChartParam]
          rw [γScreenWit_apply,
            dIotaS2Wit_symm_eq_fderiv i hy' (EuclideanSpace.single A (1 : ℝ)),
            dIotaS2Wit_symm_eq_fderiv i hy' (EuclideanSpace.single B (1 : ℝ)),
            bScreenParam_eq_bScreenWit]
          rfl
        have hχ_eq_ev : (fun y' => χ_c u v y' A B) =ᶠ[𝓝 y]
            fun y' => psiWitDeriv1 v * F_χp_all (y', (psiWit v, aLogWit v)) A B +
              aLogWitDeriv1 v * F_χa_all (y', (psiWit v, aLogWit v)) A B := by
          filter_upwards [hU.mem_nhds hy_tgt] with y' hy'
          exact χ_chart_eq_param i u hv_lo hv.2 hy' A B
        let ι_y : Vec2 →L[ℝ] Vec2 × (ℝ × ℝ) := (ContinuousLinearMap.id ℝ Vec2).prod 0
        have hemb_y : HasFDerivAt (fun y' : Vec2 => (y', (psiWit v, aLogWit v))) ι_y y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const (psiWit v, aLogWit v) y)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have : (fun s_u => γ_c s_u v y A B) = fun _ => γ_c 0 v y A B := funext fun _ => rfl
          rw [this, deriv_const, abs_zero]; exact hCH_nn
        · rw [hγ_eq_ev.fderiv_eq]
          let evAB : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) B).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) A)
          have hDiff : DifferentiableAt ℝ (fun y' : Vec2 => F_γ_all (y', (psiWit v, aLogWit v))) y := by
            have h1 : DifferentiableAt ℝ F_γ_all (y, (psiWit v, aLogWit v)) :=
              (hγ_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy_tgt, trivial⟩)).differentiableAt one_ne_zero
            exact (h1.hasFDerivAt.comp y hemb_y).differentiableAt
          have hcomp_fd : fderiv ℝ (fun y' => evAB (F_γ_all (y', (psiWit v, aLogWit v)))) y =
              evAB.comp (fderiv ℝ (fun y' => F_γ_all (y', (psiWit v, aLogWit v))) y) :=
            (evAB.hasFDerivAt.comp y hDiff.hasFDerivAt).fderiv
          have hev_norm : ‖evAB‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
            rw [one_mul]; dsimp [evAB]
            exact le_trans (norm_le_pi_norm (g A) B) (norm_le_pi_norm g A)
          change ‖fderiv ℝ (fun y' => evAB (F_γ_all (y', (psiWit v, aLogWit v)))) y‖ ≤ C_H
          rw [hcomp_fd]
          calc ‖evAB.comp (fderiv ℝ (fun y' => F_γ_all (y', (psiWit v, aLogWit v))) y)‖
              ≤ ‖evAB‖ * ‖fderiv ℝ (fun y' => F_γ_all (y', (psiWit v, aLogWit v))) y‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * M_γ := mul_le_mul hev_norm (hM_γ y hy _ hpa).2 (norm_nonneg _) zero_le_one
            _ ≤ C_H := by linarith
        · dsimp only [χ_c]
          rw [χ_chart_eq_param i u hv_lo hv.2 hy_tgt A B]
          have hdp := abs_psiWitDeriv1_le_envWit hv_lo hv.2
          have hda := abs_aLogWitDeriv1_le_envWit hv_lo hv.2
          have hp_le : |FχPParam i A B (y, (psiWit v, aLogWit v))| ≤ M_χp := by
            have h1 := le_trans (norm_le_pi_norm (F_χp_all (y, (psiWit v, aLogWit v)) A) B)
              (norm_le_pi_norm (F_χp_all (y, (psiWit v, aLogWit v))) A)
            simpa [F_χp_all, Real.norm_eq_abs] using le_trans h1 (hM_χp y hy _ hpa).1
          have ha_le : |FχAParam i A B (y, (psiWit v, aLogWit v))| ≤ M_χa := by
            have h1 := le_trans (norm_le_pi_norm (F_χa_all (y, (psiWit v, aLogWit v)) A) B)
              (norm_le_pi_norm (F_χa_all (y, (psiWit v, aLogWit v))) A)
            simpa [F_χa_all, Real.norm_eq_abs] using le_trans h1 (hM_χa y hy _ hpa).1
          calc |psiWitDeriv1 v * FχPParam i A B (y, (psiWit v, aLogWit v)) +
                aLogWitDeriv1 v * FχAParam i A B (y, (psiWit v, aLogWit v))|
              ≤ |psiWitDeriv1 v| * |FχPParam i A B (y, (psiWit v, aLogWit v))| +
                  |aLogWitDeriv1 v| * |FχAParam i A B (y, (psiWit v, aLogWit v))| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ envWit (-v) * M_χp + envWit (-v) * M_χa :=
                add_le_add (mul_le_mul hdp hp_le (abs_nonneg _) (envWit_nonneg_all _))
                  (mul_le_mul hda ha_le (abs_nonneg _) (envWit_nonneg_all _))
            _ ≤ 1 + M_χ * envWit (-v) := by dsimp [M_χ]; linarith
        · rw [hχ_eq_ev.fderiv_eq]
          let evAB : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) B).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) A)
          have hev_norm : ‖evAB‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
            rw [one_mul]; dsimp [evAB]
            exact le_trans (norm_le_pi_norm (g A) B) (norm_le_pi_norm g A)
          have h1P : DifferentiableAt ℝ F_χp_all (y, (psiWit v, aLogWit v)) :=
            (hχp_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy_tgt, trivial⟩)).differentiableAt one_ne_zero
          have h1A : DifferentiableAt ℝ F_χa_all (y, (psiWit v, aLogWit v)) :=
            (hχa_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy_tgt, trivial⟩)).differentiableAt one_ne_zero
          have hfdP_in : HasFDerivAt (fun y' : Vec2 => F_χp_all (y', (psiWit v, aLogWit v)))
              ((fderiv ℝ F_χp_all (y, (psiWit v, aLogWit v))).comp ι_y) y :=
            (h1P.hasFDerivAt.comp y hemb_y).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)
          have hfdA_in : HasFDerivAt (fun y' : Vec2 => F_χa_all (y', (psiWit v, aLogWit v)))
              ((fderiv ℝ F_χa_all (y, (psiWit v, aLogWit v))).comp ι_y) y :=
            (h1A.hasFDerivAt.comp y hemb_y).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)
          have hDiffP : DifferentiableAt ℝ (fun y' : Vec2 => evAB (F_χp_all (y', (psiWit v, aLogWit v)))) y :=
            ((evAB.hasFDerivAt.comp y hfdP_in).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)).differentiableAt
          have hDiffA : DifferentiableAt ℝ (fun y' : Vec2 => evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y :=
            ((evAB.hasFDerivAt.comp y hfdA_in).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)).differentiableAt
          have hfdP_le : ‖fderiv ℝ (fun y' : Vec2 => evAB (F_χp_all (y', (psiWit v, aLogWit v)))) y‖ ≤ M_χp := by
            have hc : fderiv ℝ (fun y' : Vec2 => evAB (F_χp_all (y', (psiWit v, aLogWit v)))) y =
                evAB.comp (fderiv ℝ (fun y' : Vec2 => F_χp_all (y', (psiWit v, aLogWit v))) y) :=
              ((evAB.hasFDerivAt.comp y hfdP_in.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ => rfl)).fderiv
            rw [hc]
            calc ‖evAB.comp (fderiv ℝ (fun y' => F_χp_all (y', (psiWit v, aLogWit v))) y)‖
                ≤ ‖evAB‖ * ‖fderiv ℝ (fun y' => F_χp_all (y', (psiWit v, aLogWit v))) y‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * M_χp := mul_le_mul hev_norm (hM_χp y hy _ hpa).2 (norm_nonneg _) zero_le_one
              _ = M_χp := one_mul _
          have hfdA_le : ‖fderiv ℝ (fun y' : Vec2 => evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y‖ ≤ M_χa := by
            have hc : fderiv ℝ (fun y' : Vec2 => evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y =
                evAB.comp (fderiv ℝ (fun y' : Vec2 => F_χa_all (y', (psiWit v, aLogWit v))) y) :=
              ((evAB.hasFDerivAt.comp y hfdA_in.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ => rfl)).fderiv
            rw [hc]
            calc ‖evAB.comp (fderiv ℝ (fun y' => F_χa_all (y', (psiWit v, aLogWit v))) y)‖
                ≤ ‖evAB‖ * ‖fderiv ℝ (fun y' => F_χa_all (y', (psiWit v, aLogWit v))) y‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * M_χa := mul_le_mul hev_norm (hM_χa y hy _ hpa).2 (norm_nonneg _) zero_le_one
              _ = M_χa := one_mul _
          have hlin : fderiv ℝ (fun y' =>
              psiWitDeriv1 v * evAB (F_χp_all (y', (psiWit v, aLogWit v))) +
                aLogWitDeriv1 v * evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y =
              psiWitDeriv1 v • fderiv ℝ (fun y' => evAB (F_χp_all (y', (psiWit v, aLogWit v)))) y +
                aLogWitDeriv1 v • fderiv ℝ (fun y' => evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y := by
            exact ((hDiffP.hasFDerivAt.const_smul (psiWitDeriv1 v)).add
              (hDiffA.hasFDerivAt.const_smul (aLogWitDeriv1 v))).fderiv
          change ‖fderiv ℝ (fun y' =>
              psiWitDeriv1 v * evAB (F_χp_all (y', (psiWit v, aLogWit v))) +
                aLogWitDeriv1 v * evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y‖ ≤ h_env v
          rw [hlin]
          have hdp := abs_psiWitDeriv1_le_envWit hv_lo hv.2
          have hda := abs_aLogWitDeriv1_le_envWit hv_lo hv.2
          calc ‖psiWitDeriv1 v • fderiv ℝ (fun y' => evAB (F_χp_all (y', (psiWit v, aLogWit v)))) y +
                aLogWitDeriv1 v • fderiv ℝ (fun y' => evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y‖
              ≤ |psiWitDeriv1 v| * ‖fderiv ℝ (fun y' => evAB (F_χp_all (y', (psiWit v, aLogWit v)))) y‖ +
                  |aLogWitDeriv1 v| * ‖fderiv ℝ (fun y' => evAB (F_χa_all (y', (psiWit v, aLogWit v)))) y‖ := by
                rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← norm_smul, ← norm_smul]; exact norm_add_le _ _
            _ ≤ envWit (-v) * M_χp + envWit (-v) * M_χa :=
                add_le_add (mul_le_mul hdp hfdP_le (norm_nonneg _) (envWit_nonneg_all _))
                  (mul_le_mul hda hfdA_le (norm_nonneg _) (envWit_nonneg_all _))
            _ ≤ 1 + M_χ * envWit (-v) := by dsimp [M_χ]; linarith
        · have : (fun s_u => χ_c s_u v y A B) = fun _ => χ_c 0 v y A B := funext fun _ => rfl
          rw [this, deriv_const, abs_zero]
          have hsum_nn : 0 ≤ ∑ C : Fin 2, ∑ D : Fin 2, |χ_c u v y C D| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          exact mul_nonneg hCH_nn (by linarith)

/-! ## Section 3: Five-Mode Data, Projection, Closed-Form `fCHWit`, and `hf_CH_bianchi` -/

def c0HarmInvWit : ℝ := (Real.sqrt (15 / (32 * Real.pi)))⁻¹

lemma c0HarmInvWit_pos : 0 < c0HarmInvWit := by
  dsimp [c0HarmInvWit]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)))

def fModeWit (m : Fin 5) (s : ℝ) : ℂ :=
  if m = (2 : Fin 5) ∧ (4 : ℝ) ≤ s then
    ((c0HarmInvWit / (8 * (s + 1) * Real.sqrt (s - 2)) : ℝ) : ℂ)
  else 0

lemma hf_mode_meas_Wit :
    ∀ m : Fin 5, AEStronglyMeasurable (fModeWit m) (volume.restrict (Set.Ici (4 : ℝ))) := by
  intro m
  refine (Measurable.aestronglyMeasurable ?_)
  by_cases hm : m = (2 : Fin 5)
  · have heq : fModeWit m = (Set.Ici (4 : ℝ)).indicator
        (fun s : ℝ => ((c0HarmInvWit / (8 * (s + 1) * Real.sqrt (s - 2)) : ℝ) : ℂ)) := by
      funext s
      by_cases hs : (4 : ℝ) ≤ s
      · simp [fModeWit, hm, hs]
      · simp [fModeWit, hm, hs]
    rw [heq]
    refine (Complex.continuous_ofReal.measurable.comp ?_).indicator measurableSet_Ici
    exact measurable_const.div
      ((measurable_const.mul (measurable_id.add measurable_const)).mul
        (measurable_id.sub measurable_const).sqrt)
  · have heq : fModeWit m = fun _ => (0 : ℂ) := funext fun s => by simp [fModeWit, hm]
    rw [heq]; exact measurable_const

lemma hf_mode_l2_Wit :
    ∀ m : Fin 5, ∫⁻ s in Set.Ici (4 : ℝ), (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
  intro m
  by_cases hm : m = (2 : Fin 5)
  · subst hm
    have hpt : ∀ s ∈ Set.Ici (4 : ℝ),
        (‖fModeWit 2 s‖₊ : ℝ≥0∞) ^ 2 ≤
          ENNReal.ofReal (c0HarmInvWit ^ 2) * ENNReal.ofReal ((1 / s) ^ 2) := by
      intro s hs
      have hs4 : (4 : ℝ) ≤ s := hs
      have hc0 := c0HarmInvWit_pos
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (s - 2) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
        exact Real.sqrt_le_sqrt (by linarith)
      have hden_ge : s ≤ 8 * (s + 1) * Real.sqrt (s - 2) := by nlinarith
      have hnorm_le : ‖fModeWit 2 s‖ ≤ c0HarmInvWit * (1 / s) := by
        simp only [fModeWit, true_and, hs4, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (div_nonneg hc0.le (by positivity)), mul_one_div]
        exact div_le_div_of_nonneg_left hc0.le (by linarith) hden_ge
      have h1 : (‖fModeWit 2 s‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖fModeWit 2 s‖ ^ 2) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [h1, ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have := mul_self_le_mul_self (norm_nonneg _) hnorm_le
      nlinarith
    calc ∫⁻ s in Set.Ici (4 : ℝ), (‖fModeWit 2 s‖₊ : ℝ≥0∞) ^ 2
        ≤ ∫⁻ s in Set.Ici (4 : ℝ),
            ENNReal.ofReal (c0HarmInvWit ^ 2) * ENNReal.ofReal ((1 / s) ^ 2) :=
          setLIntegral_mono' measurableSet_Ici hpt
      _ = ENNReal.ofReal (c0HarmInvWit ^ 2) *
            ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal ((1 / s) ^ 2) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((measurable_const.div measurable_id).pow_const 2))
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_sq_Ici_four_lt_top
  · have h0 : ∀ s : ℝ, (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2 = 0 := fun s => by simp [fModeWit, hm]
    simp [h0]

lemma hf_mode_blowup_Wit :
    ∫⁻ s in Set.Ici (4 : ℝ),
      ENNReal.ofReal (Real.rpow s 2) * ∑ m : Fin 5, (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2 = ⊤ := by
  let c_low : ℝ := c0HarmInvWit ^ 2 / 256
  have hc_pos : 0 < c_low := div_pos (sq_pos_of_pos c0HarmInvWit_pos) (by norm_num)
  have hpt : ∀ s ∈ Set.Ici (4 : ℝ),
      ENNReal.ofReal c_low * ENNReal.ofReal (1 / s) ≤
        ENNReal.ofReal (Real.rpow s 2) * ∑ m : Fin 5, (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2 := by
    intro s hs
    have hs4 : (4 : ℝ) ≤ s := hs
    have hc0 := c0HarmInvWit_pos
    have hsingle : (‖fModeWit 2 s‖₊ : ℝ≥0∞) ^ 2 ≤
        ∑ m : Fin 5, (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2 :=
      Finset.single_le_sum (f := fun m : Fin 5 => (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_univ (2 : Fin 5))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsingle zero_le)
    have h1 : (‖fModeWit 2 s‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖fModeWit 2 s‖ ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h1, show Real.rpow s 2 = s ^ 2 from Real.rpow_two s, ← ENNReal.ofReal_mul hc_pos.le,
      ← ENNReal.ofReal_mul (sq_nonneg s)]
    apply ENNReal.ofReal_le_ofReal
    simp only [fModeWit, true_and, hs4, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq_s2 : Real.sqrt (s - 2) ^ 2 = s - 2 := Real.sq_sqrt (by linarith)
    have hden_sq : (8 * (s + 1) * Real.sqrt (s - 2)) ^ 2 = 64 * (s + 1) ^ 2 * (s - 2) := by
      calc (8 * (s + 1) * Real.sqrt (s - 2)) ^ 2
          = 64 * (s + 1) ^ 2 * (Real.sqrt (s - 2)) ^ 2 := by ring
        _ = 64 * (s + 1) ^ 2 * (s - 2) := by rw [hsq_s2]
    have hden_pos : 0 < 64 * (s + 1) ^ 2 * (s - 2) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by linarith)
    have hden_le : 64 * (s + 1) ^ 2 * (s - 2) ≤ 256 * s ^ 3 := by
      have h_s1 : s + 1 ≤ 2 * s := by linarith
      have h_s2 : s - 2 ≤ s := by linarith
      nlinarith [sq_nonneg s]
    rw [div_pow, hden_sq]
    dsimp [c_low]
    rw [show c0HarmInvWit ^ 2 / 256 * (1 / s) = (s ^ 2 * c0HarmInvWit ^ 2) / (256 * s ^ 3) by
      field_simp [ (show s ≠ 0 by linarith) ]]
    rw [show s ^ 2 * (c0HarmInvWit ^ 2 / (64 * (s + 1) ^ 2 * (s - 2))) =
      (s ^ 2 * c0HarmInvWit ^ 2) / (64 * (s + 1) ^ 2 * (s - 2)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hge : ENNReal.ofReal c_low *
      (∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal (1 / s)) ≤
      ∫⁻ s in Set.Ici (4 : ℝ),
        ENNReal.ofReal (Real.rpow s 2) * ∑ m : Fin 5, (‖fModeWit m s‖₊ : ℝ≥0∞) ^ 2 := by
    have hcm : ENNReal.ofReal c_low * (∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal (1 / s)) =
        ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal c_low * ENNReal.ofReal (1 / s) :=
      (lintegral_const_mul (ENNReal.ofReal c_low)
        (f := fun s : ℝ => ENNReal.ofReal (1 / s))
        (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id))).symm
    rw [hcm]
    exact setLIntegral_mono' measurableSet_Ici hpt
  rw [lintegral_inv_Ici_four_eq_top,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hge
  exact top_unique hge

lemma hproj_bounds_Wit :
    ∃ (c_v C_v c_lin C_lin C_Φ C_jac : ℝ),
      0 < c_v ∧ c_v ≤ C_v ∧ 0 < c_lin ∧ c_lin ≤ C_lin ∧ 0 < C_Φ ∧ 0 < C_jac ∧
      (∀ u_bar ≥ (4 : ℝ), ∀ ϑ : S2Wit,
        c_v ≤ deriv (fun s : ℝ => s) u_bar ∧
        deriv (fun s : ℝ => s) u_bar ≤ C_v ∧
        c_lin * u_bar ≤ u_bar ∧
        u_bar ≤ C_lin * u_bar ∧
        ‖iotaS2Wit ϑ - iotaS2Wit ϑ‖ ≤ C_Φ * Real.rpow u_bar (-1 : ℝ)) ∧
      (∀ E : Set S2Wit, MeasurableSet E →
        ManifoldDivergence.metricVolumeMeasure hS2Wit E = 0 →
        ManifoldDivergence.metricVolumeMeasure hS2Wit ((id : S2Wit → S2Wit) ⁻¹' E) = 0) ∧
      (∀ g_aux : ℝ × S2Wit → ℝ≥0∞, Measurable g_aux →
        (∫⁻ p, g_aux (p.1, p.2)
          ∂((volume.restrict (Set.Ici (4 : ℝ))).prod
            (ManifoldDivergence.metricVolumeMeasure hS2Wit))) ≤
        ENNReal.ofReal C_jac *
          (∫⁻ q, g_aux q
            ∂((volume.restrict (Set.Ici (4 : ℝ))).prod
              (ManifoldDivergence.metricVolumeMeasure hS2Wit)))) := by
  refine ⟨1, 1, 1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one,
    ?_, fun _ _ h => h, fun g_aux _ => ?_⟩
  · intro u_bar hu ϑ
    rw [deriv_id'']
    refine ⟨le_rfl, le_rfl, by linarith, by linarith, ?_⟩
    rw [sub_self, norm_zero, one_mul]
    exact Real.rpow_nonneg (by linarith) _
  · rw [ENNReal.ofReal_one, one_mul]

/-- Explicit closed-form `u̲`-profile of `½ e^{-2 u̲} (ψ''(v) + q² a_log'(v) ψ'(v))` at
`v = vOfUBar (1/2) u̲ = -e^{-u̲}` (`wLogWit v = u̲ + 1`). -/
def hCurvUBarWit (s q_lat : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((2 * (s + 1) ^ 2 - 9 * (s + 1) + 12) / (8 * (s + 1) ^ 3 * Real.sqrt (s - 2)) -
      q_lat ^ 2 * Real.sqrt (s - 2) / (256 * (s + 1) ^ 5))

lemma vOfUBar_half (s : ℝ) : vOfUBar (1 / 2 : ℝ) s = -Real.exp (-s) := by
  unfold vOfUBar; ring_nf

lemma vOfUBar_half_mem {s : ℝ} (hs : 3 < s) :
    vOfUBar (1 / 2 : ℝ) s ∈ Set.Ioo (-δ0Wit) 0 := by
  rw [vOfUBar_half]
  refine ⟨?_, neg_lt_zero.mpr (Real.exp_pos (-s))⟩
  dsimp [δ0Wit]
  linarith [Real.exp_lt_exp.mpr (show -s < -3 by linarith)]

lemma wLogWit_vOfUBar_half (s : ℝ) : wLogWit (vOfUBar (1 / 2 : ℝ) s) = s + 1 := by
  rw [vOfUBar_half, wLogWit, neg_neg, Real.log_exp]
  ring

lemma hCurvUBarWit_eq_v {s : ℝ} (hs : 3 < s) (q_lat : ℝ) :
    let v := vOfUBar (1 / 2 : ℝ) s
    Real.exp (-2 * s) * ((1 / 2 : ℝ) *
      (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v)) =
    hCurvUBarWit s q_lat := by
  intro v
  have hw : wLogWit v = s + 1 := wLogWit_vOfUBar_half s
  have hnv : -v = Real.exp (-s) := by dsimp [v]; rw [vOfUBar_half]; ring
  have hnv_pos : 0 < -v := by rw [hnv]; exact Real.exp_pos (-s)
  have hnv_sq : (-v) ^ 2 = Real.exp (-2 * s) := by
    rw [hnv, sq, ← Real.exp_add]; congr 1; ring
  have hw_pos : 0 < s + 1 := by linarith
  have hsq_pos : 0 < Real.sqrt (s - 2) := Real.sqrt_pos.mpr (by linarith)
  have hv_ne : v ≠ 0 := (neg_pos.mp hnv_pos).ne
  dsimp [psiWitDeriv2, psiWitDeriv1, aLogWitDeriv1, hCurvUBarWit]
  rw [hw, show s + 1 - 3 = s - 2 by ring, ← hnv_sq]
  field_simp [hv_ne, hnv_pos.ne', hw_pos.ne', hsq_pos.ne']
  ring

lemma hCurvUBarWit_lower_bound {s q_lat : ℝ} (hs : 4 ≤ s) (hq0 : 0 ≤ q_lat) (hq1 : q_lat ≤ 1) :
    15 / (512 * (s + 1) * Real.sqrt (s - 2)) ≤ hCurvUBarWit s q_lat := by
  have hw_pos : 0 < s + 1 := by linarith
  have hsq_pos : 0 < Real.sqrt (s - 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq_s2 : Real.sqrt (s - 2) ^ 2 = s - 2 := Real.sq_sqrt (by linarith)
  have h1 : (1 / 2 : ℝ) * (s + 1) ^ 2 ≤ 2 * (s + 1) ^ 2 - 9 * (s + 1) + 12 := by
    nlinarith [sq_nonneg (s - 2)]
  have hterm1 : 1 / (16 * (s + 1) * Real.sqrt (s - 2)) ≤
      (2 * (s + 1) ^ 2 - 9 * (s + 1) + 12) / (8 * (s + 1) ^ 3 * Real.sqrt (s - 2)) := by
    rw [show 1 / (16 * (s + 1) * Real.sqrt (s - 2)) =
      ((1 / 2 : ℝ) * (s + 1) ^ 2) / (8 * (s + 1) ^ 3 * Real.sqrt (s - 2)) by
      field_simp [hw_pos.ne', hsq_pos.ne']; ring]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hterm2 : q_lat ^ 2 * Real.sqrt (s - 2) / (256 * (s + 1) ^ 5) ≤
      1 / (256 * (s + 1) * Real.sqrt (s - 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq_sq : q_lat ^ 2 ≤ 1 := by nlinarith
    have hprod : Real.sqrt (s - 2) * Real.sqrt (s - 2) = s - 2 := by
      rw [← sq, hsq_s2]
    calc q_lat ^ 2 * Real.sqrt (s - 2) * (256 * (s + 1) * Real.sqrt (s - 2))
        = 256 * (s + 1) * q_lat ^ 2 * (Real.sqrt (s - 2) * Real.sqrt (s - 2)) := by ring
      _ = 256 * (s + 1) * q_lat ^ 2 * (s - 2) := by rw [hprod]
      _ ≤ 256 * (s + 1) * 1 * (s + 1) := by
          have : q_lat ^ 2 * (s - 2) ≤ 1 * (s + 1) :=
            mul_le_mul hq_sq (by linarith) (by linarith) zero_le_one
          nlinarith
      _ ≤ 1 * (256 * (s + 1) ^ 5) := by
          have : (1 : ℝ) ≤ (s + 1) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith
  dsimp [hCurvUBarWit]
  have hsub : 1 / (16 * (s + 1) * Real.sqrt (s - 2)) - 1 / (256 * (s + 1) * Real.sqrt (s - 2)) =
      15 / (256 * (s + 1) * Real.sqrt (s - 2)) := by
    field_simp [hw_pos.ne', hsq_pos.ne']; ring
  have hhalf : (1 / 2 : ℝ) * (15 / (256 * (s + 1) * Real.sqrt (s - 2))) =
      15 / (512 * (s + 1) * Real.sqrt (s - 2)) := by
    field_simp [hw_pos.ne', hsq_pos.ne']; ring
  linarith

def screenFactorWit (ξ V₁ V₂ : Vec3) (p : ℝ) : ℝ :=
  let q_lat := 1 - (ξ 2) ^ 2
  Real.exp (q_lat * p) * (V₁ 2 * V₂ 2) -
    Real.exp (-(q_lat * p)) * (wCrossFunctional ξ V₁ * wCrossFunctional ξ V₂)

def gSmoothFactorWit (i : Fin 2) (v : ℝ) (ϑ : S2Wit) : ℂ :=
  let gs := gramSchmidtScreenBasis2 (γScreenWit 0 v) (eChartS2Wit i) ϑ
  let ξ := iotaS2Wit ϑ
  let V₁ := dIotaS2Wit ϑ gs.1
  let V₂ := dIotaS2Wit ϑ gs.2
  let S₁₁ := screenFactorWit ξ V₁ V₁ (psiWit v)
  let S₂₂ := screenFactorWit ξ V₂ V₂ (psiWit v)
  let S₁₂ := screenFactorWit ξ V₁ V₂ (psiWit v)
  ((-(1 / 2 : ℝ) * (S₁₁ - S₂₂) : ℝ) : ℂ) - Complex.I * (S₁₂ : ℂ)

def fCHWit (i : Fin 2) (_ : ℝ) (s : ℝ) (ϑ : S2Wit) : ℂ :=
  ((hCurvUBarWit s (1 - ((iotaS2Wit ϑ) 2) ^ 2) : ℝ) : ℂ) *
    gSmoothFactorWit i (vOfUBar (1 / 2 : ℝ) s) ϑ

lemma psi_tf_eq_exp_mul_fCHWit (i : Fin 2)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) {s : ℝ} (hs : 3 < s) (ϑ : S2Wit) :
    let v := vOfUBar (1 / 2 : ℝ) s
    let q := ΦWit u v ϑ
    let dv_vec := curveVelocity (I := I₄) (fun τ => ΦWit u τ ϑ) v
    let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ
    let L_vec := dv_vec + ι_tan (bvCollarWit u v ϑ)
    let E₄ := (ΩSqCollarWit u v ϑ)⁻¹ • L_vec
    let gs := gramSchmidtScreenBasis2 (γScreenWit u v) (eChartS2Wit i) ϑ
    let E₁ := ι_tan gs.1
    let E₂ := ι_tan gs.2
    let R_eval := (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval
    let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
    let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
    let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
    let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
    psi_tf = ((Real.exp (4 * (1 / 2 : ℝ) * s) * 1 : ℝ) : ℂ) * fCHWit i u s ϑ := by
  intro v q dv_vec ι_tan L_vec E₄ gs E₁ E₂ R_eval R₁₁ R₂₂ R₁₂ psi_tf
  have hv : v ∈ Set.Ioo (-δ0Wit) 0 := vOfUBar_half_mem hs
  have hL : L_vec = dv_vec := by dsimp [L_vec, bvCollarWit]; rw [map_zero, add_zero]
  have hE4 : E₄ = (ΩSqCollarWit u v ϑ)⁻¹ • dv_vec := by dsimp [E₄]; rw [hL]
  have hgs : gs = gramSchmidtScreenBasis2 (γScreenWit 0 v) (eChartS2Wit i) ϑ := rfl
  have h11 : R₁₁ = (1 / 2 : ℝ) *
      (psiWitDeriv2 v + (1 - ((iotaS2Wit ϑ) 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
      screenFactorWit (iotaS2Wit ϑ) (dIotaS2Wit ϑ gs.1) (dIotaS2Wit ϑ gs.1) (psiWit v) := by
    dsimp only [R₁₁, R_eval, E₁, q, ι_tan]; rw [hE4]
    exact loweredRiemann_ΦWit_screen hu hv ϑ gs.1 gs.1
  have h22 : R₂₂ = (1 / 2 : ℝ) *
      (psiWitDeriv2 v + (1 - ((iotaS2Wit ϑ) 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
      screenFactorWit (iotaS2Wit ϑ) (dIotaS2Wit ϑ gs.2) (dIotaS2Wit ϑ gs.2) (psiWit v) := by
    dsimp only [R₂₂, R_eval, E₂, q, ι_tan]; rw [hE4]
    exact loweredRiemann_ΦWit_screen hu hv ϑ gs.2 gs.2
  have h12 : R₁₂ = (1 / 2 : ℝ) *
      (psiWitDeriv2 v + (1 - ((iotaS2Wit ϑ) 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
      screenFactorWit (iotaS2Wit ϑ) (dIotaS2Wit ϑ gs.1) (dIotaS2Wit ϑ gs.2) (psiWit v) := by
    dsimp only [R₁₂, R_eval, E₁, E₂, q, ι_tan]; rw [hE4]
    exact loweredRiemann_ΦWit_screen hu hv ϑ gs.1 gs.2
  have hexp_h : Real.exp (4 * (1 / 2 : ℝ) * s) * 1 *
      hCurvUBarWit s (1 - ((iotaS2Wit ϑ) 2) ^ 2) =
      (1 / 2 : ℝ) *
        (psiWitDeriv2 v + (1 - ((iotaS2Wit ϑ) 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) := by
    rw [← hCurvUBarWit_eq_v hs (1 - ((iotaS2Wit ϑ) 2) ^ 2)]
    dsimp [v]
    have hmul : Real.exp (4 * (1 / 2 : ℝ) * s) * Real.exp (-2 * s) = 1 := by
      have hz : 4 * (1 / 2 : ℝ) * s + -2 * s = 0 := by ring
      rw [← Real.exp_add, hz, Real.exp_zero]
    linear_combination
      ((1 / 2 : ℝ) *
        (psiWitDeriv2 (vOfUBar (1 / 2 : ℝ) s) +
          (1 - ((iotaS2Wit ϑ) 2) ^ 2) ^ 2 * aLogWitDeriv1 (vOfUBar (1 / 2 : ℝ) s) *
            psiWitDeriv1 (vOfUBar (1 / 2 : ℝ) s))) * hmul
  dsimp only [psi_tf, fCHWit, gSmoothFactorWit]
  rw [h11, h22, h12, hgs]
  have hcast := congrArg Complex.ofReal hexp_h
  push_cast at hcast ⊢
  rw [← hcast]
  ring

lemma hf_CH_bianchi_Wit :
    ∀ (i : Fin 2), ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      ∃ (c_tr : ℝ) (E_bianchi : ℝ → S2Wit → ℝ),
        0 < c_tr ∧
        Measurable E_bianchi.uncurry ∧
        (∫⁻ p, ENNReal.ofReal (Real.rpow p.1 2) * ENNReal.ofReal ((E_bianchi p.1 p.2) ^ 2)
          ∂((volume.restrict (Set.Ici (4 : ℝ))).prod
            (ManifoldDivergence.metricVolumeMeasure hS2Wit)) < ⊤) ∧
        ∀ u_bar ≥ (4 : ℝ), ∀ ϑ ∈ (eChartS2Wit i).source,
          |(iotaS2Wit ϑ) 2| < 1 →
          0 ≤ E_bianchi u_bar ϑ ∧
          ‖(∑ m : Fin 5,
              fModeWit m u_bar * spin2SphericalHarmonicL2 m (iotaS2Wit ϑ)) + (0 : ℂ)‖ ≤
            c_tr⁻¹ * ‖fCHWit i u u_bar ϑ‖ + E_bianchi u_bar ϑ := by
  intro i u hu
  refine ⟨1 / 32, fun _ _ => 0, by norm_num, measurable_const, by simp, ?_⟩
  intro s hs4 ϑ hϑ hlt
  refine ⟨le_rfl, ?_⟩
  rw [add_zero, add_zero]
  have hs3 : (3 : ℝ) < s := by linarith
  have hw_pos : 0 < s + 1 := by linarith
  have hrt_pos : 0 < Real.sqrt (s - 2) := Real.sqrt_pos.mpr (by linarith)
  let v := vOfUBar (1 / 2 : ℝ) s
  have hv : v ∈ Set.Ioo (-δ0Wit) 0 := vOfUBar_half_mem hs3
  -- Compute `‖fCHWit i u s ϑ‖ = exp(-2 s) * |αPrWit v ξ|`
  have hpsi_eq := psi_tf_eq_exp_mul_fCHWit i hu hs3 ϑ
  have htf_norm := (trace_and_psi_tf_ΦWit i hu hv hϑ).2 hlt
  have hL_simpl : curveVelocity (I := I₄) (fun τ => ΦWit u τ ϑ) v +
      mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ (bvCollarWit u v ϑ) =
      curveVelocity (I := I₄) (fun τ => ΦWit u τ ϑ) v := by
    dsimp [bvCollarWit]; rw [map_zero, add_zero]
  dsimp only at hpsi_eq htf_norm
  rw [hL_simpl] at hpsi_eq
  have hnorm_prod : |αPrWit v (iotaS2Wit ϑ)| = Real.exp (2 * s) * ‖fCHWit i u s ϑ‖ := by
    rw [← htf_norm, hpsi_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 4 * (1 / 2 : ℝ) * s = 2 * s by ring, mul_one, abs_of_pos (Real.exp_pos _)]
  have hnorm_fCH : ‖fCHWit i u s ϑ‖ = Real.exp (-2 * s) * |αPrWit v (iotaS2Wit ϑ)| := by
    rw [hnorm_prod, ← mul_assoc, ← Real.exp_add, show -2 * s + 2 * s = 0 by ring,
      Real.exp_zero, one_mul]
  -- Lower bound `Real.exp (-2 * s) * |αPrWit v ξ|`
  let ξ := iotaS2Wit ϑ
  let q_lat := 1 - (ξ 2) ^ 2
  have hξ_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1 := norm_iotaS2Wit_sq ϑ
  have hq_pos : 0 < q_lat := by
    dsimp [q_lat]; rw [abs_lt] at hlt; nlinarith [hlt.1, hlt.2]
  have hq1 : q_lat ≤ 1 := by dsimp [q_lat]; nlinarith [sq_nonneg (ξ 2)]
  have hΩ_hi : omegaSqWit v ξ ≤ 2 := (omegaSqWit_bounds hv.1 hv.2.le ϑ.2).2
  have hΩ_pos : 0 < omegaSqWit v ξ := lt_of_lt_of_le (by norm_num) (omegaSqWit_bounds hv.1 hv.2.le ϑ.2).1
  have hΩ_inv_sq : (1 / 4 : ℝ) ≤ (omegaSqWit v ξ)⁻¹ ^ 2 := by
    rw [inv_pow]
    have hsq_le : (omegaSqWit v ξ) ^ 2 ≤ 4 := by nlinarith
    simpa [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hΩ_pos) hsq_le
  have hh_lo := hCurvUBarWit_lower_bound hs4 hq_pos.le hq1
  have hh_pos : 0 < hCurvUBarWit s q_lat := lt_of_lt_of_le (by positivity) hh_lo
  have hfCH_lo : q_lat / (256 * (s + 1) * Real.sqrt (s - 2)) ≤ ‖fCHWit i u s ϑ‖ := by
    rw [hnorm_fCH]
    dsimp only [αPrWit]
    have hα_eq : Real.exp (-2 * s) *
        |(1 / 2 : ℝ) * (1 - (ξ 2) ^ 2) * (omegaSqWit v ξ)⁻¹ ^ 2 *
          (psiWitDeriv2 v + (1 - (ξ 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v)| =
        q_lat * (omegaSqWit v ξ)⁻¹ ^ 2 * hCurvUBarWit s q_lat := by
      have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
      rw [← abs_of_pos hexp_pos, ← abs_mul]
      have hinside : Real.exp (-2 * s) *
          ((1 / 2 : ℝ) * (1 - (ξ 2) ^ 2) * (omegaSqWit v ξ)⁻¹ ^ 2 *
            (psiWitDeriv2 v + (1 - (ξ 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v)) =
          q_lat * (omegaSqWit v ξ)⁻¹ ^ 2 *
            (Real.exp (-2 * s) * ((1 / 2 : ℝ) *
              (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v))) := by
        dsimp [q_lat]; ring
      rw [hinside, hCurvUBarWit_eq_v hs3 q_lat,
        abs_of_pos (mul_pos (mul_pos hq_pos (by positivity)) hh_pos)]
    change q_lat / (256 * (s + 1) * Real.sqrt (s - 2)) ≤
      Real.exp (-2 * s) *
        |(1 / 2 : ℝ) * (1 - (ξ 2) ^ 2) * (omegaSqWit v ξ)⁻¹ ^ 2 *
          (psiWitDeriv2 v + (1 - (ξ 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v)|
    rw [hα_eq]
    have h1 : q_lat * (1 / 4 : ℝ) * (15 / (512 * (s + 1) * Real.sqrt (s - 2))) ≤
        q_lat * (omegaSqWit v ξ)⁻¹ ^ 2 * hCurvUBarWit s q_lat := by
      have ha : q_lat * (1 / 4 : ℝ) ≤ q_lat * (omegaSqWit v ξ)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left hΩ_inv_sq hq_pos.le
      exact mul_le_mul ha hh_lo (by positivity) (by positivity)
    have h2 : q_lat / (256 * (s + 1) * Real.sqrt (s - 2)) ≤
        q_lat * (1 / 4 : ℝ) * (15 / (512 * (s + 1) * Real.sqrt (s - 2))) := by
      have hden_pos : 0 < (s + 1) * Real.sqrt (s - 2) := by positivity
      have hq_div : q_lat / ((s + 1) * Real.sqrt (s - 2)) > 0 := div_pos hq_pos hden_pos
      have hlhs : q_lat / (256 * (s + 1) * Real.sqrt (s - 2)) =
          (1 / 256 : ℝ) * (q_lat / ((s + 1) * Real.sqrt (s - 2))) := by
        field_simp [hw_pos.ne', hrt_pos.ne']
      have hrhs : q_lat * (1 / 4 : ℝ) * (15 / (512 * (s + 1) * Real.sqrt (s - 2))) =
          (15 / 2048 : ℝ) * (q_lat / ((s + 1) * Real.sqrt (s - 2))) := by
        field_simp [hw_pos.ne', hrt_pos.ne']; norm_num
      rw [hlhs, hrhs]
      nlinarith
    exact le_trans h2 h1
  -- Evaluate LHS sum `∑ m : Fin 5, fModeWit m s * spin2SphericalHarmonicL2 m ξ`
  have hsum_eq : (∑ m : Fin 5, fModeWit m s * spin2SphericalHarmonicL2 m ξ) =
      ((q_lat / (8 * (s + 1) * Real.sqrt (s - 2)) : ℝ) : ℂ) := by
    have honly2 : ∀ m : Fin 5, m ≠ (2 : Fin 5) →
        fModeWit m s * spin2SphericalHarmonicL2 m ξ = 0 := fun m hm => by
      simp [fModeWit, hm]
    rw [Finset.sum_eq_single (2 : Fin 5) (fun m _ hm => honly2 m hm) (by simp)]
    simp only [fModeWit, true_and, hs4, ↓reduceIte, spin2SphericalHarmonicL2]
    have hc0_pos : 0 < Real.sqrt (15 / (32 * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))
    have hxy : (ξ 0) ^ 2 + (ξ 1) ^ 2 = q_lat := by dsimp [q_lat]; linarith [hξ_sq]
    rw [hxy]
    dsimp [c0HarmInvWit]
    push_cast
    have hc_ne : ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hc0_pos.ne'
    field_simp [hc_ne]
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hq_pos (by positivity))]
  have h32 : ((1 / 32 : ℝ)⁻¹) * (q_lat / (256 * (s + 1) * Real.sqrt (s - 2))) =
      q_lat / (8 * (s + 1) * Real.sqrt (s - 2)) := by
    field_simp [hw_pos.ne', hrt_pos.ne']; norm_num
  nlinarith [hfCH_lo]

/-! ## Section 4: Smooth Coordinate Factorization of `fCHWit` and `hf_CH_regularity_and_riemann` -/

private lemma abs_sinh_lt_cosh (r : ℝ) : |Real.sinh r| < Real.cosh r := by
  rw [abs_lt]
  have h1 : Real.cosh r - Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh r + Real.sinh r = Real.exp r := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  constructor <;> linarith [Real.exp_pos r, Real.exp_pos (-r)]

private lemma bScreenParam_pos_of_perp {ξ V : Vec3}
    (hξ : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1)
    (hperp : ⟪ξ, V⟫ = 0) (hV : V ≠ 0) (pa : ℝ × ℝ) :
    0 < bScreenParam ξ V V pa := by
  dsimp [bScreenParam]
  refine mul_pos (Real.exp_pos _) ?_
  have hVV_pos : 0 < ⟪V, V⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hV)
  let q := 1 - (ξ 2) ^ 2
  have hq_nn : 0 ≤ q := by dsimp [q]; nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), hξ]
  have hquad := sphere_tangent_quad_sum hξ hperp hperp
  have hsig_abs : |sigmaBilinS2 ξ V V| ≤ q * ⟪V, V⟫ := by
    rw [sigmaBilinS2_apply, abs_le]
    have hs1 := sq_nonneg (V 2)
    have hs2 := sq_nonneg (wCrossFunctional ξ V)
    constructor <;> dsimp [q] <;> nlinarith
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hsig0 : sigmaBilinS2 ξ V V = 0 :=
      abs_nonpos_iff.mp (by simpa [← hq0] using hsig_abs)
    change 0 < Real.cosh (q * pa.1) * ⟪V, V⟫ +
      pa.1 * sinhcReal (q * pa.1) * sigmaBilinS2 ξ V V
    rw [← hq0, zero_mul, Real.cosh_zero, one_mul, hsig0, mul_zero, add_zero]
    exact hVV_pos
  · have hterm_abs : |pa.1 * sinhcReal (q * pa.1) * sigmaBilinS2 ξ V V| ≤
        |Real.sinh (q * pa.1)| * ⟪V, V⟫ := by
      calc |pa.1 * sinhcReal (q * pa.1) * sigmaBilinS2 ξ V V|
          = |pa.1 * sinhcReal (q * pa.1)| * |sigmaBilinS2 ξ V V| := abs_mul _ _
        _ ≤ |pa.1 * sinhcReal (q * pa.1)| * (q * ⟪V, V⟫) :=
            mul_le_mul_of_nonneg_left hsig_abs (abs_nonneg _)
        _ = (|q| * |pa.1 * sinhcReal (q * pa.1)|) * ⟪V, V⟫ := by
            rw [abs_of_pos hq_pos]; ring
        _ = |q * pa.1 * sinhcReal (q * pa.1)| * ⟪V, V⟫ := by
            rw [← abs_mul, ← mul_assoc]
        _ = |Real.sinh (q * pa.1)| * ⟪V, V⟫ := by rw [mul_sinhcReal]
    have hlt_cosh : |Real.sinh (q * pa.1)| * ⟪V, V⟫ < Real.cosh (q * pa.1) * ⟪V, V⟫ :=
      mul_lt_mul_of_pos_right (abs_sinh_lt_cosh (q * pa.1)) hVV_pos
    have hneg := neg_le_of_abs_le hterm_abs
    change 0 < Real.cosh (q * pa.1) * ⟪V, V⟫ +
      pa.1 * sinhcReal (q * pa.1) * sigmaBilinS2 ξ V V
    linarith

def e1VecParam (i : Fin 2) (x : Vec2 × (ℝ × ℝ)) : Vec3 :=
  (Real.sqrt (bScreenParam (ξChartWit i x.1)
    (VChartWit i 0 x.1) (VChartWit i 0 x.1) x.2))⁻¹ • VChartWit i 0 x.1

def b2OrthVecParam (i : Fin 2) (x : Vec2 × (ℝ × ℝ)) : Vec3 :=
  VChartWit i 1 x.1 -
    (bScreenParam (ξChartWit i x.1) (VChartWit i 1 x.1) (e1VecParam i x) x.2) • e1VecParam i x

def e2VecParam (i : Fin 2) (x : Vec2 × (ℝ × ℝ)) : Vec3 :=
  (Real.sqrt (bScreenParam (ξChartWit i x.1)
    (b2OrthVecParam i x) (b2OrthVecParam i x) x.2))⁻¹ • b2OrthVecParam i x

def gSmoothParam (i : Fin 2) (x : Vec2 × (ℝ × ℝ)) : ℂ :=
  let ξ := ξChartWit i x.1
  let V₁ := e1VecParam i x
  let V₂ := e2VecParam i x
  let S₁₁ := screenFactorWit ξ V₁ V₁ x.2.1
  let S₂₂ := screenFactorWit ξ V₂ V₂ x.2.1
  let S₁₂ := screenFactorWit ξ V₁ V₂ x.2.1
  ((-(1 / 2 : ℝ) * (S₁₁ - S₂₂) : ℝ) : ℂ) - Complex.I * (S₁₂ : ℂ)

lemma gSmoothParam_eq_factor (i : Fin 2) {y : Vec2} (hy : y ∈ (eChartS2Wit i).target) (v : ℝ) :
    gSmoothParam i (y, (psiWit v, aLogWit v)) =
      gSmoothFactorWit i v ((eChartS2Wit i).symm y) := by
  let ϑ := (eChartS2Wit i).symm y
  let gs := gramSchmidtScreenBasis2 (γScreenWit 0 v) (eChartS2Wit i) ϑ
  have hsymm_eq : (eChartS2Wit i) ϑ = y := (eChartS2Wit i).right_inv hy
  have hb1 : dIotaS2Wit ϑ
      (mfderiv I₂ I₂ (eChartS2Wit i).symm ((eChartS2Wit i) ϑ) (EuclideanSpace.single 0 (1 : ℝ))) =
      VChartWit i 0 y := by
    rw [hsymm_eq, dIotaS2Wit_symm_eq_fderiv i hy]; rfl
  have hb2 : dIotaS2Wit ϑ
      (mfderiv I₂ I₂ (eChartS2Wit i).symm ((eChartS2Wit i) ϑ) (EuclideanSpace.single 1 (1 : ℝ))) =
      VChartWit i 1 y := by
    rw [hsymm_eq, dIotaS2Wit_symm_eq_fderiv i hy]; rfl
  have hE1 : dIotaS2Wit ϑ gs.1 = e1VecParam i (y, (psiWit v, aLogWit v)) := by
    dsimp only [gs, gramSchmidtScreenBasis2, e1VecParam]
    rw [map_smul, hb1, γScreenWit_apply, hb1, ← bScreenParam_eq_bScreenWit]
    rfl
  let b2_t : TangentSpace I₂ ϑ :=
    mfderiv I₂ I₂ (eChartS2Wit i).symm ((eChartS2Wit i) ϑ) (EuclideanSpace.single 1 (1 : ℝ))
  let b2_orth : TangentSpace I₂ ϑ := b2_t - (γScreenWit 0 v ϑ b2_t gs.1) • gs.1
  have hb2_orth : dIotaS2Wit ϑ b2_orth = b2OrthVecParam i (y, (psiWit v, aLogWit v)) := by
    dsimp only [b2_orth, b2OrthVecParam]
    rw [map_sub, map_smul, hb2, γScreenWit_apply, hb2, hE1, ← bScreenParam_eq_bScreenWit]
    rfl
  have hgs2 : gs.2 = (Real.sqrt (γScreenWit 0 v ϑ b2_orth b2_orth))⁻¹ • b2_orth := rfl
  have hE2 : dIotaS2Wit ϑ gs.2 = e2VecParam i (y, (psiWit v, aLogWit v)) := by
    dsimp only [e2VecParam]
    rw [hgs2, map_smul, γScreenWit_apply, hb2_orth, ← bScreenParam_eq_bScreenWit]
    rfl
  dsimp only [gSmoothParam, gSmoothFactorWit]
  change ((-(1 / 2 : ℝ) *
      (screenFactorWit (ξChartWit i y) (e1VecParam i (y, (psiWit v, aLogWit v)))
        (e1VecParam i (y, (psiWit v, aLogWit v))) (psiWit v) -
       screenFactorWit (ξChartWit i y) (e2VecParam i (y, (psiWit v, aLogWit v)))
        (e2VecParam i (y, (psiWit v, aLogWit v))) (psiWit v)) : ℝ) : ℂ) -
    Complex.I * ((screenFactorWit (ξChartWit i y) (e1VecParam i (y, (psiWit v, aLogWit v)))
        (e2VecParam i (y, (psiWit v, aLogWit v))) (psiWit v) : ℝ) : ℂ) =
    ((-(1 / 2 : ℝ) *
      (screenFactorWit (iotaS2Wit ϑ) (dIotaS2Wit ϑ gs.1) (dIotaS2Wit ϑ gs.1) (psiWit v) -
       screenFactorWit (iotaS2Wit ϑ) (dIotaS2Wit ϑ gs.2) (dIotaS2Wit ϑ gs.2) (psiWit v)) : ℝ) : ℂ) -
    Complex.I * ((screenFactorWit (iotaS2Wit ϑ) (dIotaS2Wit ϑ gs.1) (dIotaS2Wit ϑ gs.2) (psiWit v) : ℝ) : ℂ)
  rw [hE1, hE2]
  rfl

lemma contDiffOn_gSmoothParam (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gSmoothParam i) ((eChartS2Wit i).target ×ˢ Set.univ) := by
  let Dom : Set (Vec2 × (ℝ × ℝ)) := (eChartS2Wit i).target ×ˢ Set.univ
  have hξ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => ξChartWit i x.1) Dom :=
    (contDiffOn_ξChartWit i).comp contDiffOn_fst fun _ hx => hx.1
  have hV0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => VChartWit i 0 x.1) Dom :=
    (contDiffOn_VChartWit i 0).comp contDiffOn_fst fun _ hx => hx.1
  have hV1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => VChartWit i 1 x.1) Dom :=
    (contDiffOn_VChartWit i 1).comp contDiffOn_fst fun _ hx => hx.1
  have hn1_pos : ∀ x ∈ Dom, 0 < bScreenParam (ξChartWit i x.1)
      (VChartWit i 0 x.1) (VChartWit i 0 x.1) x.2 := by
    intro x hx
    have hξ_sq := norm_iotaS2Wit_sq ((eChartS2Wit i).symm x.1)
    have hperp : ⟪ξChartWit i x.1, VChartWit i 0 x.1⟫ = 0 := by
      dsimp [VChartWit]; rw [← dIotaS2Wit_symm_eq_fderiv i hx.1]
      exact inner_iotaS2Wit_dIotaS2Wit_self _ _
    have hne : VChartWit i 0 x.1 ≠ 0 :=
      fderiv_ξChartWit_ne_zero i hx.1 (by intro h; have := congrArg (fun z : Vec2 => z 0) h; norm_num [EuclideanSpace.single] at this)
    exact bScreenParam_pos_of_perp hξ_sq hperp hne x.2
  have hn1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec2 × (ℝ × ℝ) => bScreenParam (ξChartWit i x.1)
        (VChartWit i 0 x.1) (VChartWit i 0 x.1) x.2) Dom :=
    (contDiff_bScreenParam.comp_contDiffOn
      (hξ.prodMk (hV0.prodMk (hV0.prodMk contDiffOn_snd)))).congr fun _ _ => rfl
  have hsq1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec2 × (ℝ × ℝ) => (Real.sqrt (bScreenParam (ξChartWit i x.1)
        (VChartWit i 0 x.1) (VChartWit i 0 x.1) x.2))⁻¹) Dom := by
    refine (ContDiffOn.inv ?_ fun x hx => (Real.sqrt_pos.mpr (hn1_pos x hx)).ne')
    intro x hx
    exact ((Real.contDiffAt_sqrt (hn1_pos x hx).ne').comp_contDiffWithinAt x (hn1_cd x hx))
  have hE1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (e1VecParam i) Dom :=
    (hsq1_cd.smul hV0).congr fun _ _ => rfl
  have hbp1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec2 × (ℝ × ℝ) => bScreenParam (ξChartWit i x.1)
        (VChartWit i 1 x.1) (e1VecParam i x) x.2) Dom :=
    (contDiff_bScreenParam.comp_contDiffOn
      (hξ.prodMk (hV1.prodMk (hE1_cd.prodMk contDiffOn_snd)))).congr fun _ _ => rfl
  have hb2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (b2OrthVecParam i) Dom :=
    (hV1.sub (hbp1_cd.smul hE1_cd)).congr fun _ _ => rfl
  have hn2_pos : ∀ x ∈ Dom, 0 < bScreenParam (ξChartWit i x.1)
      (b2OrthVecParam i x) (b2OrthVecParam i x) x.2 := by
    intro x hx
    have hξ_sq := norm_iotaS2Wit_sq ((eChartS2Wit i).symm x.1)
    have hperp0 : ⟪ξChartWit i x.1, VChartWit i 0 x.1⟫ = 0 := by
      dsimp [VChartWit]; rw [← dIotaS2Wit_symm_eq_fderiv i hx.1]
      exact inner_iotaS2Wit_dIotaS2Wit_self _ _
    have hperp1 : ⟪ξChartWit i x.1, VChartWit i 1 x.1⟫ = 0 := by
      dsimp [VChartWit]; rw [← dIotaS2Wit_symm_eq_fderiv i hx.1]
      exact inner_iotaS2Wit_dIotaS2Wit_self _ _
    have hperp : ⟪ξChartWit i x.1, b2OrthVecParam i x⟫ = 0 := by
      dsimp [b2OrthVecParam, e1VecParam]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hperp0, hperp1]
      ring
    have hne : b2OrthVecParam i x ≠ 0 := by
      intro h0
      dsimp [b2OrthVecParam, e1VecParam, VChartWit] at h0
      let c := bScreenParam (ξChartWit i x.1) (fderiv ℝ (ξChartWit i) x.1 (EuclideanSpace.single 1 1))
        ((Real.sqrt (bScreenParam (ξChartWit i x.1) (fderiv ℝ (ξChartWit i) x.1 (EuclideanSpace.single 0 1))
          (fderiv ℝ (ξChartWit i) x.1 (EuclideanSpace.single 0 1)) x.2))⁻¹ •
          fderiv ℝ (ξChartWit i) x.1 (EuclideanSpace.single 0 1)) x.2 *
        (Real.sqrt (bScreenParam (ξChartWit i x.1) (fderiv ℝ (ξChartWit i) x.1 (EuclideanSpace.single 0 1))
          (fderiv ℝ (ξChartWit i) x.1 (EuclideanSpace.single 0 1)) x.2))⁻¹
      have hlin : fderiv ℝ (ξChartWit i) x.1
          (EuclideanSpace.single 1 (1 : ℝ) - c • EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
        rw [map_sub, map_smul]; simpa [c, smul_smul] using h0
      have hw_ne : (EuclideanSpace.single 1 (1 : ℝ) - c • EuclideanSpace.single 0 (1 : ℝ) : Vec2) ≠ 0 := by
        intro hw0
        have := congrArg (fun z : Vec2 => z 1) hw0
        simp [EuclideanSpace.single] at this
      exact fderiv_ξChartWit_ne_zero i hx.1 hw_ne hlin
    exact bScreenParam_pos_of_perp hξ_sq hperp hne x.2
  have hn2_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec2 × (ℝ × ℝ) => bScreenParam (ξChartWit i x.1)
        (b2OrthVecParam i x) (b2OrthVecParam i x) x.2) Dom :=
    (contDiff_bScreenParam.comp_contDiffOn
      (hξ.prodMk (hb2_cd.prodMk (hb2_cd.prodMk contDiffOn_snd)))).congr fun _ _ => rfl
  have hsq2_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec2 × (ℝ × ℝ) => (Real.sqrt (bScreenParam (ξChartWit i x.1)
        (b2OrthVecParam i x) (b2OrthVecParam i x) x.2))⁻¹) Dom := by
    refine (ContDiffOn.inv ?_ fun x hx => (Real.sqrt_pos.mpr (hn2_pos x hx)).ne')
    intro x hx
    exact ((Real.contDiffAt_sqrt (hn2_pos x hx).ne').comp_contDiffWithinAt x (hn2_cd x hx))
  have hE2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (e2VecParam i) Dom :=
    (hsq2_cd.smul hb2_cd).congr fun _ _ => rfl
  have hSF_cd : ∀ {U W : Vec2 × (ℝ × ℝ) → Vec3},
      ContDiffOn ℝ (⊤ : ℕ∞) U Dom → ContDiffOn ℝ (⊤ : ℕ∞) W Dom →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec2 × (ℝ × ℝ) => screenFactorWit (ξChartWit i x.1) (U x) (W x) x.2.1) Dom := by
    intro U W hU_c hW_c
    have pr (k : Fin 3) {f : Vec2 × (ℝ × ℝ) → Vec3}
        (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Dom) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (f x) k) Dom :=
      ((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf).congr fun _ _ => rfl
    have hp_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => x.2.1) Dom :=
      (contDiff_fst.contDiffOn.comp contDiffOn_snd (Set.mapsTo_univ _ _)).congr fun _ _ => rfl
    have hq_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 × (ℝ × ℝ) => 1 - ((ξChartWit i x.1) 2) ^ 2) Dom :=
      contDiffOn_const.sub ((pr 2 hξ).pow 2)
    have heq : (fun x : Vec2 × (ℝ × ℝ) => screenFactorWit (ξChartWit i x.1) (U x) (W x) x.2.1) =
        fun x => Real.exp ((1 - ((ξChartWit i x.1) 2) ^ 2) * x.2.1) * ((U x) 2 * (W x) 2) -
          Real.exp (-((1 - ((ξChartWit i x.1) 2) ^ 2) * x.2.1)) *
            ((-(ξChartWit i x.1 1) * (U x 0) + (ξChartWit i x.1 0) * (U x 1)) *
             (-(ξChartWit i x.1 1) * (W x 0) + (ξChartWit i x.1 0) * (W x 1))) := by
      funext x; simp [screenFactorWit, wCrossFunctional_apply]
    rw [heq]
    exact (((Real.contDiff_exp.comp_contDiffOn (hq_c.mul hp_c)).congr fun _ _ => rfl).mul
        ((pr 2 hU_c).mul (pr 2 hW_c))).sub
      (((Real.contDiff_exp.comp_contDiffOn (hq_c.mul hp_c).neg).congr fun _ _ => rfl).mul
        ((((pr 1 hξ).neg.mul (pr 0 hU_c)).add ((pr 0 hξ).mul (pr 1 hU_c))).mul
         (((pr 1 hξ).neg.mul (pr 0 hW_c)).add ((pr 0 hξ).mul (pr 1 hW_c)))))
  have h11 := hSF_cd hE1_cd hE1_cd
  have h22 := hSF_cd hE2_cd hE2_cd
  have h12 := hSF_cd hE1_cd hE2_cd
  exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.mul (h11.sub h22))).congr fun _ _ => rfl).sub
    (contDiffOn_const.mul
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn h12).congr fun _ _ => rfl))).congr
    fun _ _ => rfl

def paUBarWit (s : ℝ) : ℝ × ℝ :=
  (psiWit (vOfUBar (1 / 2 : ℝ) s), aLogWit (vOfUBar (1 / 2 : ℝ) s))

lemma contDiffOn_paUBarWit :
    ContDiffOn ℝ (⊤ : ℕ∞) paUBarWit (Set.Ioi (3 : ℝ)) := by
  have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (vOfUBar (1 / 2 : ℝ)) (Set.Ioi (3 : ℝ)) := by
    have heq : vOfUBar (1 / 2 : ℝ) = fun s : ℝ => -Real.exp (-s) := funext vOfUBar_half
    rw [heq]
    exact (Real.contDiff_exp.comp contDiff_id.neg).neg.contDiffOn
  have hv_maps : Set.MapsTo (vOfUBar (1 / 2 : ℝ)) (Set.Ioi (3 : ℝ)) (Set.Ioo (-δ0Wit) 0) :=
    fun _ hs => vOfUBar_half_mem hs
  exact (contDiffOn_psiWit.comp hv_cd hv_maps).prodMk (contDiffOn_aLogWit.comp hv_cd hv_maps)

lemma deriv_paUBarWit_le {s : ℝ} (hs : 4 ≤ s) :
    ‖deriv paUBarWit s‖ ≤ 1 / s := by
  have hs3 : (3 : ℝ) < s := by linarith
  have hv : vOfUBar (1 / 2 : ℝ) s ∈ Set.Ioo (-δ0Wit) 0 := vOfUBar_half_mem hs3
  have hdv : HasDerivAt (vOfUBar (1 / 2 : ℝ)) (Real.exp (-s)) s := by
    have heq : vOfUBar (1 / 2 : ℝ) = fun τ : ℝ => -Real.exp (-τ) := funext vOfUBar_half
    rw [heq]
    exact (((hasDerivAt_id s).neg.exp).neg).congr_deriv (by dsimp; ring)
  have hp := (hasDerivAt_psiWit hv.1 hv.2).comp s hdv
  have ha := (hasDerivAt_aLogWit hv.1 hv.2).comp s hdv
  have hpa_hd : HasDerivAt paUBarWit _ s :=
    (hp.prodMk ha).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [hpa_hd.deriv, Prod.norm_def]
  have hnv : -vOfUBar (1 / 2 : ℝ) s = Real.exp (-s) := by
    rw [vOfUBar_half]; ring
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
  have hw : wLogWit (vOfUBar (1 / 2 : ℝ) s) = s + 1 := wLogWit_vOfUBar_half s
  have hs_pos : 0 < s := by linarith
  have hsq_le : Real.sqrt (s - 2) ≤ s + 1 := by
    have h1 : Real.sqrt (s - 2) ^ 2 = s - 2 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (s - 2)]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    have heq : psiWitDeriv1 (vOfUBar (1 / 2 : ℝ) s) * Real.exp (-s) =
        Real.sqrt (s - 2) / (4 * (s + 1) ^ 2) := by
      dsimp [psiWitDeriv1]; rw [hnv, hw, show s + 1 - 3 = s - 2 by ring]
      field_simp [hexp_pos.ne', (show s + 1 ≠ 0 by linarith)]
    rw [heq, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
    rw [div_le_div_iff₀ (by positivity) hs_pos]
    nlinarith
  · rw [Real.norm_eq_abs]
    have heq : aLogWitDeriv1 (vOfUBar (1 / 2 : ℝ) s) * Real.exp (-s) =
        -(64 * (s + 1) ^ 3)⁻¹ := by
      dsimp [aLogWitDeriv1]; rw [hnv, hw]
      field_simp [hexp_pos.ne', (show s + 1 ≠ 0 by linarith)]
    rw [heq, abs_neg, abs_of_nonneg (inv_nonneg.mpr (by positivity)), ← one_div]
    exact one_div_le_one_div_of_le hs_pos (by nlinarith [sq_nonneg s])

lemma contDiffOn_hCurvUBarWit :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => hCurvUBarWit p.1 p.2)
      (Set.Ioi (3 : ℝ) ×ˢ Set.univ) := by
  let Dom : Set (ℝ × ℝ) := Set.Ioi (3 : ℝ) ×ˢ Set.univ
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) Prod.fst Dom := contDiffOn_fst
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) Prod.snd Dom := contDiffOn_snd
  have hs1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 + 1) Dom := hs.add contDiffOn_const
  have hrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sqrt (p.1 - 2)) Dom := by
    intro p hp
    have hpos : (0 : ℝ) < p.1 - 2 := by linarith [Set.mem_Ioi.mp hp.1]
    exact (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt p
      ((hs.sub contDiffOn_const) p hp)
  have hden1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 8 * (p.1 + 1) ^ 3 * Real.sqrt (p.1 - 2)) Dom :=
    (contDiffOn_const.mul (hs1.pow 3)).mul hrt
  have hden1_ne : ∀ p ∈ Dom, 8 * (p.1 + 1) ^ 3 * Real.sqrt (p.1 - 2) ≠ 0 := by
    intro p hp
    have hp3 : 3 < p.1 := hp.1
    have : 0 < 8 * (p.1 + 1) ^ 3 * Real.sqrt (p.1 - 2) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
    exact this.ne'
  have hden2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 256 * (p.1 + 1) ^ 5) Dom :=
    contDiffOn_const.mul (hs1.pow 5)
  have hden2_ne : ∀ p ∈ Dom, 256 * (p.1 + 1) ^ 5 ≠ 0 := by
    intro p hp
    have hp3 : 3 < p.1 := hp.1
    positivity
  have hnum1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * (p.1 + 1) ^ 2 - 9 * (p.1 + 1) + 12) Dom :=
    ((contDiffOn_const.mul (hs1.pow 2)).sub (contDiffOn_const.mul hs1)).add contDiffOn_const
  exact contDiffOn_const.mul
    ((hnum1.div hden1 hden1_ne).sub (((hq.pow 2).mul hrt).div hden2 hden2_ne))

lemma hCurvUBarWit_upper_and_derivs {s q : ℝ} (hs : 4 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |hCurvUBarWit s q| ≤ 1 / s ∧
    |deriv (fun q' => hCurvUBarWit s q') q| ≤ 1 / s ∧
    |deriv (fun τ => hCurvUBarWit τ q) s| ≤ 2 * (1 / s) := by
  have hs_pos : 0 < s := by linarith
  have hw_pos : 0 < s + 1 := by linarith
  have hs2_pos : 0 < s - 2 := by linarith
  have hrt_pos : 0 < Real.sqrt (s - 2) := Real.sqrt_pos.mpr hs2_pos
  have hrt_ge1 : 1 ≤ Real.sqrt (s - 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrt_le : Real.sqrt (s - 2) ≤ s + 1 := by
    have := Real.sq_sqrt hs2_pos.le
    nlinarith [Real.sqrt_nonneg (s - 2)]
  have hq_sq : q ^ 2 ≤ 1 := by nlinarith
  have hu1_le : (s + 1)⁻¹ ≤ 1 / s := by
    rw [← one_div]; exact one_div_le_one_div_of_le hs_pos (by linarith)
  have hu1_le1 : (s + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hirt_le1 : (Real.sqrt (s - 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrt_ge1
  refine ⟨?_, ?_, ?_⟩
  · -- `|hCurvUBarWit s q| ≤ 1 / s`
    have hlo := hCurvUBarWit_lower_bound hs hq0 hq1
    have hpos : 0 ≤ hCurvUBarWit s q := le_trans (by positivity) hlo
    rw [abs_of_nonneg hpos]
    dsimp [hCurvUBarWit]
    have ht2_nn : 0 ≤ q ^ 2 * Real.sqrt (s - 2) / (256 * (s + 1) ^ 5) := by positivity
    have ht1_le : (2 * (s + 1) ^ 2 - 9 * (s + 1) + 12) /
        (8 * (s + 1) ^ 3 * Real.sqrt (s - 2)) ≤ 1 / s := by
      rw [div_le_div_iff₀ (by positivity) hs_pos, one_mul]
      have hnum_le : 2 * (s + 1) ^ 2 - 9 * (s + 1) + 12 ≤ 2 * (s + 1) ^ 2 := by linarith
      calc (2 * (s + 1) ^ 2 - 9 * (s + 1) + 12) * s
          ≤ (2 * (s + 1) ^ 2) * (s + 1) :=
            mul_le_mul hnum_le (by linarith) hs_pos.le (by positivity)
        _ = 2 * (s + 1) ^ 3 * 1 := by ring
        _ ≤ 8 * (s + 1) ^ 3 * Real.sqrt (s - 2) := by
            nlinarith [pow_pos hw_pos 3]
    linarith [one_div_nonneg.mpr hs_pos.le]
  · -- `|deriv_q hCurvUBarWit| ≤ 1 / s`
    have hdq : HasDerivAt (fun q' : ℝ => hCurvUBarWit s q')
        (-(q * Real.sqrt (s - 2) / (256 * (s + 1) ^ 5))) q := by
      have h1 : HasDerivAt (fun q' : ℝ => q' ^ 2 * (Real.sqrt (s - 2) / (256 * (s + 1) ^ 5)))
          (((2 : ℕ) * q ^ (2 - 1) * 1) * (Real.sqrt (s - 2) / (256 * (s + 1) ^ 5))) q :=
        (((hasDerivAt_id q).pow 2).mul_const _).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      have h2 := ((hasDerivAt_const q
        ((2 * (s + 1) ^ 2 - 9 * (s + 1) + 12) / (8 * (s + 1) ^ 3 * Real.sqrt (s - 2)))).sub h1).const_mul (1 / 2 : ℝ)
      have h3 : HasDerivAt (fun q' : ℝ => hCurvUBarWit s q') _ q :=
        h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q' => by dsimp [hCurvUBarWit]; ring)
      exact h3.congr_deriv (by push_cast; ring)
    rw [hdq.deriv, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hs_pos, one_mul]
    have hqs_le : q * Real.sqrt (s - 2) * s ≤ 1 * (s + 1) * (s + 1) := by
      have h1 : q * Real.sqrt (s - 2) ≤ 1 * (s + 1) :=
        mul_le_mul hq1 hrt_le (Real.sqrt_nonneg _) zero_le_one
      exact mul_le_mul h1 (by linarith) hs_pos.le (by positivity)
    have hpow : (s + 1) ^ 2 ≤ 256 * (s + 1) ^ 5 := by
      have : (1 : ℝ) ≤ (s + 1) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [sq_nonneg (s + 1)]
    linarith
  · -- `|deriv_s hCurvUBarWit| ≤ 2 * (1 / s)` via partial-fraction decomposition on `(3, ∞)`
    let g_pf : ℝ → ℝ := fun τ =>
      ((1 / 8 : ℝ) * (τ + 1)⁻¹ - (9 / 16 : ℝ) * ((τ + 1)⁻¹) ^ 2 +
        (3 / 4 : ℝ) * ((τ + 1)⁻¹) ^ 3) * (Real.sqrt (τ - 2))⁻¹ -
      ((1 / 512 : ℝ) * q ^ 2) * (Real.sqrt (τ - 2) * ((τ + 1)⁻¹) ^ 5)
    have hev : (fun τ => hCurvUBarWit τ q) =ᶠ[𝓝 s] g_pf := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (3 : ℝ) < s by linarith)] with τ hτ
      have hτ1 : 0 < τ + 1 := by linarith [Set.mem_Ioi.mp hτ]
      have hτrt : 0 < Real.sqrt (τ - 2) := Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hτ])
      dsimp [hCurvUBarWit, g_pf]
      field_simp [hτ1.ne', hτrt.ne']
      ring
    rw [hev.deriv_eq]
    have hu1 : HasDerivAt (fun τ : ℝ => (τ + 1)⁻¹) (-((s + 1) ^ 2)⁻¹) s :=
      (((hasDerivAt_id s).add_const (1 : ℝ)).inv hw_pos.ne').congr_deriv (by dsimp; ring)
    have hu2 := hu1.pow 2
    have hu3 := hu1.pow 3
    have hu5 := hu1.pow 5
    have hrt : HasDerivAt (fun τ : ℝ => Real.sqrt (τ - 2)) ((2 * Real.sqrt (s - 2))⁻¹) s := by
      simpa [one_div] using ((hasDerivAt_id s).sub_const (2 : ℝ)).sqrt hs2_pos.ne'
    have hirt := hrt.inv hrt_pos.ne'
    have hpoly := ((hu1.const_mul (1 / 8 : ℝ)).sub (hu2.const_mul (9 / 16 : ℝ))).add
      (hu3.const_mul (3 / 4 : ℝ))
    have hterm1 := hpoly.mul hirt
    have hterm2 := (hrt.mul hu5).const_mul ((1 / 512 : ℝ) * q ^ 2)
    have htot := hterm1.sub hterm2
    have htot' := htot.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ : ℝ => (rfl : _ = g_pf τ))
    change |deriv g_pf s| ≤ 2 * (1 / s)
    rw [htot'.deriv]
    dsimp only [Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    -- Bound each piece cleanly
    have hu1_nn : 0 ≤ (s + 1)⁻¹ := inv_nonneg.mpr hw_pos.le
    have hirt_nn : 0 ≤ (Real.sqrt (s - 2))⁻¹ := inv_nonneg.mpr hrt_pos.le
    have hu2_le : ((s + 1) ^ 2)⁻¹ ≤ 1 / s := by
      have : ((s + 1) ^ 2)⁻¹ = (s + 1)⁻¹ * (s + 1)⁻¹ := by rw [sq, mul_inv]
      rw [this]; nlinarith
    have hu1_pow_le1 : ∀ k : ℕ, ((s + 1)⁻¹) ^ k ≤ 1 := fun k =>
      pow_le_one₀ hu1_nn hu1_le1
    have hirt_der_le : |(2 * Real.sqrt (s - 2))⁻¹ / Real.sqrt (s - 2) ^ 2| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_inv, mul_inv]
      have hsq_ge1 : (1 : ℝ) ≤ (Real.sqrt (s - 2)) ^ 2 := by nlinarith
      have hsq_inv : ((Real.sqrt (s - 2)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge1
      nlinarith
    have hpoly_val_abs : |(1 / 8 : ℝ) * (s + 1)⁻¹ - (9 / 16 : ℝ) * ((s + 1)⁻¹) ^ 2 +
        (3 / 4 : ℝ) * ((s + 1)⁻¹) ^ 3| ≤ 1 / s := by
      have hp2_nn : 0 ≤ ((s + 1)⁻¹) ^ 2 := by positivity
      have hp3_nn : 0 ≤ ((s + 1)⁻¹) ^ 3 := by positivity
      have hp2 : ((s + 1)⁻¹) ^ 2 ≤ (s + 1)⁻¹ := by rw [sq]; nlinarith
      have hp3 : ((s + 1)⁻¹) ^ 3 ≤ (s + 1)⁻¹ := by
        rw [pow_succ, sq]; nlinarith [hu1_pow_le1 2]
      rw [abs_le]; constructor <;> linarith
    have hpoly_der_abs : |(1 / 8 : ℝ) * -((s + 1) ^ 2)⁻¹ -
        (9 / 16 : ℝ) * ((2 : ℕ) * ((s + 1)⁻¹) ^ (2 - 1) * -((s + 1) ^ 2)⁻¹) +
        (3 / 4 : ℝ) * ((3 : ℕ) * ((s + 1)⁻¹) ^ (3 - 1) * -((s + 1) ^ 2)⁻¹)| ≤
        3 * ((s + 1) ^ 2)⁻¹ := by
      have h1 := hu1_pow_le1 1
      have h2 := hu1_pow_le1 2
      have hu2_nn : 0 ≤ ((s + 1) ^ 2)⁻¹ := by positivity
      push_cast
      rw [abs_le]; constructor <;> nlinarith
    have hrt_u4 : Real.sqrt (s - 2) * ((s + 1)⁻¹) ^ 4 ≤ 1 := by
      have h1 : Real.sqrt (s - 2) * (s + 1)⁻¹ ≤ 1 := by
        calc Real.sqrt (s - 2) * (s + 1)⁻¹ ≤ (s + 1) * (s + 1)⁻¹ :=
              mul_le_mul_of_nonneg_right hrt_le hu1_nn
          _ = 1 := mul_inv_cancel₀ hw_pos.ne'
      have h3 := hu1_pow_le1 3
      calc Real.sqrt (s - 2) * ((s + 1)⁻¹) ^ 4
          = (Real.sqrt (s - 2) * (s + 1)⁻¹) * ((s + 1)⁻¹) ^ 3 := by ring
        _ ≤ 1 * 1 := mul_le_mul h1 h3 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have ht2_abs : |((1 / 512 : ℝ) * q ^ 2) *
        ((2 * Real.sqrt (s - 2))⁻¹ * ((s + 1)⁻¹) ^ 5 +
          Real.sqrt (s - 2) * ((5 : ℕ) * ((s + 1)⁻¹) ^ (5 - 1) * -((s + 1) ^ 2)⁻¹))| ≤
        (1 / 64 : ℝ) * (1 / s) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (1 / 512 : ℝ) * q ^ 2 by positivity)]
      have ha1 : |(2 * Real.sqrt (s - 2))⁻¹ * ((s + 1)⁻¹) ^ 5| ≤ 1 / s := by
        rw [abs_of_nonneg (by positivity)]
        have h2inv : (2 * Real.sqrt (s - 2))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith)
        have h5 : ((s + 1)⁻¹) ^ 5 ≤ 1 / s := by
          calc ((s + 1)⁻¹) ^ 5 = ((s + 1)⁻¹) ^ 4 * (s + 1)⁻¹ := by ring
            _ ≤ 1 * (1 / s) := mul_le_mul (hu1_pow_le1 4) hu1_le hu1_nn zero_le_one
            _ = 1 / s := one_mul _
        calc (2 * Real.sqrt (s - 2))⁻¹ * ((s + 1)⁻¹) ^ 5
            ≤ 1 * (1 / s) := mul_le_mul h2inv h5 (by positivity) zero_le_one
          _ = 1 / s := one_mul _
      have ha2 : |Real.sqrt (s - 2) * (5 * ((s + 1)⁻¹) ^ (5 - 1) * -((s + 1) ^ 2)⁻¹)| ≤
          5 * (1 / s) := by
        have heq : |Real.sqrt (s - 2) * (5 * ((s + 1)⁻¹) ^ 4 * -((s + 1) ^ 2)⁻¹)| =
            5 * (Real.sqrt (s - 2) * ((s + 1)⁻¹) ^ 4) * ((s + 1) ^ 2)⁻¹ := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 5),
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          ring
        change |Real.sqrt (s - 2) * (5 * ((s + 1)⁻¹) ^ 4 * -((s + 1) ^ 2)⁻¹)| ≤ 5 * (1 / s)
        rw [heq]
        have hu2_nn : 0 ≤ ((s + 1) ^ 2)⁻¹ := by positivity
        calc 5 * (Real.sqrt (s - 2) * ((s + 1)⁻¹) ^ 4) * ((s + 1) ^ 2)⁻¹
            ≤ 5 * 1 * (1 / s) := by
              have h_a : 5 * (Real.sqrt (s - 2) * ((s + 1)⁻¹) ^ 4) ≤ 5 * 1 := by linarith
              exact mul_le_mul h_a hu2_le hu2_nn (by norm_num)
          _ = 5 * (1 / s) := by ring
      have hsum_in := le_trans (abs_add_le _ _) (add_le_add ha1 ha2)
      have hq_fac : (1 / 512 : ℝ) * q ^ 2 ≤ 1 / 512 := by nlinarith
      calc ((1 / 512 : ℝ) * q ^ 2) *
            |(2 * Real.sqrt (s - 2))⁻¹ * ((s + 1)⁻¹) ^ 5 +
              Real.sqrt (s - 2) * (5 * ((s + 1)⁻¹) ^ (5 - 1) * -((s + 1) ^ 2)⁻¹)|
          ≤ (1 / 512 : ℝ) * (6 * (1 / s)) :=
            mul_le_mul hq_fac (by linarith) (abs_nonneg _) (by norm_num)
        _ ≤ (1 / 64 : ℝ) * (1 / s) := by nlinarith [one_div_nonneg.mpr hs_pos.le]
    have ht1_abs : |((1 / 8 : ℝ) * -((s + 1) ^ 2)⁻¹ -
          (9 / 16 : ℝ) * ((2 : ℕ) * ((s + 1)⁻¹) ^ (2 - 1) * -((s + 1) ^ 2)⁻¹) +
          (3 / 4 : ℝ) * ((3 : ℕ) * ((s + 1)⁻¹) ^ (3 - 1) * -((s + 1) ^ 2)⁻¹)) *
          (Real.sqrt (s - 2))⁻¹ +
        ((1 / 8 : ℝ) * (s + 1)⁻¹ - (9 / 16 : ℝ) * ((s + 1)⁻¹) ^ 2 +
          (3 / 4 : ℝ) * ((s + 1)⁻¹) ^ 3) *
          (-((2 * Real.sqrt (s - 2))⁻¹) / Real.sqrt (s - 2) ^ 2)| ≤
        (3 / 2 : ℝ) * (1 / s) := by
      have hu2_tight : ((s + 1) ^ 2)⁻¹ ≤ (1 / 5 : ℝ) * (1 / s) := by
        rw [← one_div]
        have : 5 * s ≤ (s + 1) ^ 2 := by nlinarith
        have h1 := one_div_le_one_div_of_le (by positivity) this
        simpa [one_div, mul_inv, mul_comm] using h1
      have hb1 : |((1 / 8 : ℝ) * -((s + 1) ^ 2)⁻¹ -
          (9 / 16 : ℝ) * ((2 : ℕ) * ((s + 1)⁻¹) ^ (2 - 1) * -((s + 1) ^ 2)⁻¹) +
          (3 / 4 : ℝ) * ((3 : ℕ) * ((s + 1)⁻¹) ^ (3 - 1) * -((s + 1) ^ 2)⁻¹)) *
          (Real.sqrt (s - 2))⁻¹| ≤ (3 / 5 : ℝ) * (1 / s) := by
        rw [abs_mul, abs_of_nonneg hirt_nn]
        calc |((1 / 8 : ℝ) * -((s + 1) ^ 2)⁻¹ -
              (9 / 16 : ℝ) * ((2 : ℕ) * ((s + 1)⁻¹) ^ (2 - 1) * -((s + 1) ^ 2)⁻¹) +
              (3 / 4 : ℝ) * ((3 : ℕ) * ((s + 1)⁻¹) ^ (3 - 1) * -((s + 1) ^ 2)⁻¹))| *
              (Real.sqrt (s - 2))⁻¹
            ≤ (3 * ((s + 1) ^ 2)⁻¹) * 1 :=
              mul_le_mul hpoly_der_abs hirt_le1 hirt_nn (by positivity)
          _ ≤ (3 / 5 : ℝ) * (1 / s) := by linarith
      have hb2 : |((1 / 8 : ℝ) * (s + 1)⁻¹ - (9 / 16 : ℝ) * ((s + 1)⁻¹) ^ 2 +
          (3 / 4 : ℝ) * ((s + 1)⁻¹) ^ 3) *
          (-((2 * Real.sqrt (s - 2))⁻¹) / Real.sqrt (s - 2) ^ 2)| ≤
          (1 / 2 : ℝ) * (1 / s) := by
        rw [abs_mul, neg_div, abs_neg]
        calc |(1 / 8 : ℝ) * (s + 1)⁻¹ - (9 / 16 : ℝ) * ((s + 1)⁻¹) ^ 2 +
              (3 / 4 : ℝ) * ((s + 1)⁻¹) ^ 3| *
              |(2 * Real.sqrt (s - 2))⁻¹ / Real.sqrt (s - 2) ^ 2|
            ≤ (1 / s) * (1 / 2 : ℝ) :=
              mul_le_mul hpoly_val_abs hirt_der_le (abs_nonneg _) (one_div_nonneg.mpr hs_pos.le)
          _ = (1 / 2 : ℝ) * (1 / s) := by ring
      exact le_trans (abs_add_le _ _) (by linarith [one_div_nonneg.mpr hs_pos.le])
    exact le_trans (abs_sub _ _) (by linarith [one_div_nonneg.mpr hs_pos.le])

private lemma fCHWit_compact_bounds (i : Fin 2) (u : ℝ)
    {K_ang : Set Vec2} (hK_comp : IsCompact K_ang) (hK_sub : K_ang ⊆ (eChartS2Wit i).target) :
    ∃ M_K : ℝ, 1 ≤ M_K ∧
      (∀ y ∈ K_ang,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => fCHWit i u τ ((eChartS2Wit i).symm y))
          (Set.Ioi (3 : ℝ))) ∧
      ∀ s ≥ (4 : ℝ), ∀ y ∈ K_ang,
        let ϑ := (eChartS2Wit i).symm y
        ‖fCHWit i u s ϑ‖ ≤ M_K * (1 / s) ∧
        ‖deriv (fun τ => fCHWit i u τ ϑ) s‖ ≤ M_K * (1 / s) ∧
        ContDiffAt ℝ 1 (fun y' : Vec2 => fCHWit i u s ((eChartS2Wit i).symm y')) y ∧
        ‖fderiv ℝ (fun y' : Vec2 => fCHWit i u s ((eChartS2Wit i).symm y')) y‖ ≤ M_K * (1 / s) := by
  have hU := (eChartS2Wit i).open_target
  let K_pa : Set (ℝ × ℝ) := Set.Icc (-(1 / 2 : ℝ)) 0 ×ˢ Set.Icc (0 : ℝ) (2048 : ℝ)⁻¹
  have hKpa_comp : IsCompact K_pa := isCompact_Icc.prod isCompact_Icc
  have hpa_mem : ∀ s ≥ (4 : ℝ), paUBarWit s ∈ K_pa := fun s hs => by
    have hv := vOfUBar_half_mem (show (3 : ℝ) < s by linarith)
    exact ⟨psiWit_bounds hv.1 hv.2.le, aLogWit_bounds hv.1 hv.2.le⟩
  -- Bound `gSmoothParam i` and its full `fderiv` on `K_ang ×ˢ K_pa`
  have hDom_open : IsOpen ((eChartS2Wit i).target ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    hU.prod isOpen_univ
  have hG_cd := contDiffOn_gSmoothParam i
  have hG_cont : ContinuousOn (fun x => ‖gSmoothParam i x‖) (K_ang ×ˢ K_pa) :=
    continuous_norm.comp_continuousOn
      (hG_cd.continuousOn.mono (Set.prod_mono hK_sub (Set.subset_univ _)))
  have hDG_cont : ContinuousOn (fun x => ‖fderiv ℝ (gSmoothParam i) x‖) (K_ang ×ˢ K_pa) :=
    continuous_norm.comp_continuousOn
      ((hG_cd.continuousOn_fderiv_of_isOpen hDom_open (by simp)).mono
        (Set.prod_mono hK_sub (Set.subset_univ _)))
  obtain ⟨M_G0, hM_G0⟩ := (hK_comp.prod hKpa_comp).exists_bound_of_continuousOn hG_cont
  obtain ⟨M_G1, hM_G1⟩ := (hK_comp.prod hKpa_comp).exists_bound_of_continuousOn hDG_cont
  -- Bound `y ↦ 1 - ((ξChartWit i y) 2)^2` derivative on `K_ang`
  let qChart : Vec2 → ℝ := fun y => 1 - ((ξChartWit i y) 2) ^ 2
  have hqChart_cd : ContDiffOn ℝ (⊤ : ℕ∞) qChart (eChartS2Wit i).target :=
    contDiffOn_const.sub
      (((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (contDiffOn_ξChartWit i)).pow 2)
  have hDq_cont : ContinuousOn (fun y => ‖fderiv ℝ qChart y‖) K_ang :=
    continuous_norm.comp_continuousOn
      ((hqChart_cd.continuousOn_fderiv_of_isOpen hU (by simp)).mono hK_sub)
  obtain ⟨M_q, hM_q⟩ := hK_comp.exists_bound_of_continuousOn hDq_cont
  let M_G : ℝ := max 1 (max M_G0 M_G1)
  let M_q1 : ℝ := max 1 M_q
  let M_K : ℝ := 4 * M_G * M_q1
  have hMG_ge1 : 1 ≤ M_G := le_max_left 1 _
  have hMq_ge1 : 1 ≤ M_q1 := le_max_left 1 _
  refine ⟨M_K, by dsimp [M_K]; nlinarith, ?_, ?_⟩
  · -- `ContDiffOn ℝ ⊤` in `τ ∈ (3, ∞)` for fixed `y ∈ K_ang`
    intro y hy
    have hy_tgt : y ∈ (eChartS2Wit i).target := hK_sub hy
    have hf_eq : ∀ τ ∈ Set.Ioi (3 : ℝ),
        fCHWit i u τ ((eChartS2Wit i).symm y) =
          ((hCurvUBarWit τ (qChart y) : ℝ) : ℂ) * gSmoothParam i (y, paUBarWit τ) := by
      intro τ _
      dsimp [fCHWit, qChart, ξChartWit, paUBarWit]
      rw [gSmoothParam_eq_factor i hy_tgt]
    have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun τ : ℝ => ((hCurvUBarWit τ (qChart y) : ℝ) : ℂ)) (Set.Ioi (3 : ℝ)) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_hCurvUBarWit.comp (contDiffOn_id.prodMk contDiffOn_const)
          fun τ hτ => ⟨hτ, trivial⟩)).congr fun _ _ => rfl
    have hcd2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun τ : ℝ => gSmoothParam i (y, paUBarWit τ)) (Set.Ioi (3 : ℝ)) :=
      (hG_cd.comp (contDiffOn_const.prodMk contDiffOn_paUBarWit)
        fun _ _ => ⟨hy_tgt, trivial⟩).congr fun _ _ => rfl
    exact (hcd1.mul hcd2).congr hf_eq
  · intro s hs4 y hy
    have hs3 : (3 : ℝ) < s := by linarith
    have hs_pos : 0 < s := by linarith
    have hy_tgt : y ∈ (eChartS2Wit i).target := hK_sub hy
    have hpa := hpa_mem s hs4
    let ϑ := (eChartS2Wit i).symm y
    have hq0 : 0 ≤ qChart y := by
      have hsq := norm_iotaS2Wit_sq ϑ
      dsimp [qChart, ξChartWit, ϑ]
      nlinarith [sq_nonneg ((iotaS2Wit ϑ) 0), sq_nonneg ((iotaS2Wit ϑ) 1)]
    have hq1 : qChart y ≤ 1 := by
      dsimp [qChart]; nlinarith [sq_nonneg ((ξChartWit i y) 2)]
    obtain ⟨hh_abs, hh_dq, hh_ds⟩ := hCurvUBarWit_upper_and_derivs hs4 hq0 hq1
    have hG0_le : ‖gSmoothParam i (y, paUBarWit s)‖ ≤ M_G := by
      have h := hM_G0 (y, paUBarWit s) ⟨hy, hpa⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact le_trans h (le_trans (le_max_left M_G0 M_G1) (le_max_right 1 _))
    have hG1_le : ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s)‖ ≤ M_G := by
      have h := hM_G1 (y, paUBarWit s) ⟨hy, hpa⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact le_trans h (le_trans (le_max_right M_G0 M_G1) (le_max_right 1 _))
    have hDq_le : ‖fderiv ℝ qChart y‖ ≤ M_q1 := by
      have h := hM_q y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact le_trans h (le_max_right 1 M_q)
    have hf_val : ∀ y' ∈ (eChartS2Wit i).target, ∀ τ : ℝ,
        fCHWit i u τ ((eChartS2Wit i).symm y') =
          ((hCurvUBarWit τ (qChart y') : ℝ) : ℂ) * gSmoothParam i (y', paUBarWit τ) := by
      intro y' hy' τ
      dsimp [fCHWit, qChart, ξChartWit, paUBarWit]
      rw [gSmoothParam_eq_factor i hy']
    have h3MG_le_MK : 3 * M_G ≤ M_K := by dsimp [M_K]; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `‖fCHWit i u s ϑ‖ ≤ M_K * (1 / s)`
      rw [hf_val y hy_tgt s, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |hCurvUBarWit s (qChart y)| * ‖gSmoothParam i (y, paUBarWit s)‖
          ≤ (1 / s) * M_G := mul_le_mul hh_abs hG0_le (norm_nonneg _) (one_div_nonneg.mpr hs_pos.le)
        _ ≤ M_K * (1 / s) := by nlinarith [h3MG_le_MK, one_div_nonneg.mpr hs_pos.le]
    · -- `‖deriv_s fCHWit‖ ≤ M_K * (1 / s)`
      have hev_s : (fun τ => fCHWit i u τ ϑ) =ᶠ[𝓝 s]
          fun τ => Complex.ofRealCLM (hCurvUBarWit τ (qChart y)) *
            gSmoothParam i (y, paUBarWit τ) :=
        Filter.Eventually.of_forall fun τ => hf_val y hy_tgt τ
      rw [hev_s.deriv_eq]
      have hh_diff : DifferentiableAt ℝ (fun τ => hCurvUBarWit τ (qChart y)) s := by
        have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => hCurvUBarWit p.1 p.2) (s, qChart y) :=
          (contDiffOn_hCurvUBarWit.contDiffAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show ((s, qChart y) : ℝ × ℝ) ∈ Set.Ioi (3 : ℝ) ×ˢ Set.univ from ⟨hs3, trivial⟩))).differentiableAt (by simp)
        exact (h1.hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s (qChart y)))).differentiableAt
      have h1_hd : HasDerivAt (fun τ => Complex.ofRealCLM (hCurvUBarWit τ (qChart y)))
          (Complex.ofRealCLM (deriv (fun τ => hCurvUBarWit τ (qChart y)) s)) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hh_diff.hasDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      have hpa_diff : DifferentiableAt ℝ paUBarWit s :=
        (contDiffOn_paUBarWit.contDiffAt (isOpen_Ioi.mem_nhds hs3)).differentiableAt (by simp)
      have hG_at : DifferentiableAt ℝ (gSmoothParam i) (y, paUBarWit s) :=
        (hG_cd.contDiffAt (hDom_open.mem_nhds ⟨hy_tgt, trivial⟩)).differentiableAt (by simp)
      have h2_hd : HasDerivAt (fun τ => gSmoothParam i (y, paUBarWit τ))
          (fderiv ℝ (gSmoothParam i) (y, paUBarWit s) ((0 : Vec2), deriv paUBarWit s)) s :=
        (hG_at.hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s y).prodMk hpa_diff.hasDerivAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      have hprod_hd : HasDerivAt
          (fun τ => Complex.ofRealCLM (hCurvUBarWit τ (qChart y)) * gSmoothParam i (y, paUBarWit τ))
          _ s :=
        (h1_hd.mul h2_hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hprod_hd.deriv]
      have hn1 : ‖Complex.ofRealCLM (deriv (fun τ => hCurvUBarWit τ (qChart y)) s) *
          gSmoothParam i (y, paUBarWit s)‖ ≤ (2 * (1 / s)) * M_G := by
        rw [norm_mul, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hh_ds hG0_le (norm_nonneg _) (by positivity)
      have hn2 : ‖Complex.ofRealCLM (hCurvUBarWit s (qChart y)) *
          fderiv ℝ (gSmoothParam i) (y, paUBarWit s) ((0 : Vec2), deriv paUBarWit s)‖ ≤
          (1 / s) * M_G := by
        rw [norm_mul, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
        have hvec_le : ‖((0 : Vec2), deriv paUBarWit s)‖ ≤ 1 := by
          rw [Prod.norm_def, norm_zero]
          exact max_le zero_le_one (le_trans (deriv_paUBarWit_le hs4)
            (div_le_one_of_le₀ (by linarith) hs_pos.le))
        have happ_le : ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s) ((0 : Vec2), deriv paUBarWit s)‖ ≤ M_G := by
          calc ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s) ((0 : Vec2), deriv paUBarWit s)‖
              ≤ ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s)‖ * ‖((0 : Vec2), deriv paUBarWit s)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_G * 1 := mul_le_mul hG1_le hvec_le (norm_nonneg _) (by linarith)
            _ = M_G := mul_one _
        exact mul_le_mul hh_abs happ_le (norm_nonneg _) (one_div_nonneg.mpr hs_pos.le)
      refine le_trans (norm_add_le _ _) ?_
      nlinarith [h3MG_le_MK, one_div_nonneg.mpr hs_pos.le]
    · -- `ContDiffAt ℝ 1 (fun y' => fCHWit i u s (e.symm y')) y`
      have hev_y : (fun y' : Vec2 => fCHWit i u s ((eChartS2Wit i).symm y')) =ᶠ[𝓝 y]
          fun y' : Vec2 => Complex.ofRealCLM (hCurvUBarWit s (qChart y')) *
            gSmoothParam i (y', paUBarWit s) := by
        filter_upwards [hU.mem_nhds hy_tgt] with y' hy'
        exact hf_val y' hy' s
      have hcd_q : ContDiffAt ℝ 1 qChart y :=
        (hqChart_cd.contDiffAt (hU.mem_nhds hy_tgt)).of_le (by simp)
      have hcd_h : ContDiffAt ℝ 1 (fun q' : ℝ => hCurvUBarWit s q') (qChart y) := by
        have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => hCurvUBarWit p.1 p.2) (s, qChart y) :=
          (contDiffOn_hCurvUBarWit.contDiffAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show ((s, qChart y) : ℝ × ℝ) ∈ Set.Ioi (3 : ℝ) ×ˢ Set.univ from ⟨hs3, trivial⟩))).of_le (by simp)
        exact h1.comp (qChart y) (contDiffAt_const.prodMk contDiffAt_id)
      have hcd_1 : ContDiffAt ℝ 1 (fun y' : Vec2 => Complex.ofRealCLM (hCurvUBarWit s (qChart y'))) y :=
        ((Complex.ofRealCLM.contDiff (n := 1)).contDiffAt.comp y (hcd_h.comp y hcd_q))
      have hG_cd1 : ContDiffAt ℝ 1 (gSmoothParam i) (y, paUBarWit s) :=
        (hG_cd.contDiffAt (hDom_open.mem_nhds ⟨hy_tgt, trivial⟩)).of_le (by simp)
      have hcd_2 : ContDiffAt ℝ 1 (fun y' : Vec2 => gSmoothParam i (y', paUBarWit s)) y :=
        hG_cd1.comp y (contDiffAt_id.prodMk contDiffAt_const)
      exact (hcd_1.mul hcd_2).congr_of_eventuallyEq hev_y
    · -- `‖fderiv_y fCHWit‖ ≤ M_K * (1 / s)`
      have hev_y : (fun y' : Vec2 => fCHWit i u s ((eChartS2Wit i).symm y')) =ᶠ[𝓝 y]
          fun y' : Vec2 => hCurvUBarWit s (qChart y') • gSmoothParam i (y', paUBarWit s) := by
        filter_upwards [hU.mem_nhds hy_tgt] with y' hy'
        rw [hf_val y' hy' s, Complex.real_smul]
      rw [hev_y.fderiv_eq]
      have hq_diff : DifferentiableAt ℝ qChart y :=
        (hqChart_cd.contDiffAt (hU.mem_nhds hy_tgt)).differentiableAt (by simp)
      have hh_q_diff : DifferentiableAt ℝ (fun q' : ℝ => hCurvUBarWit s q') (qChart y) := by
        have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => hCurvUBarWit p.1 p.2) (s, qChart y) :=
          (contDiffOn_hCurvUBarWit.contDiffAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show ((s, qChart y) : ℝ × ℝ) ∈ Set.Ioi (3 : ℝ) ×ˢ Set.univ from ⟨hs3, trivial⟩))).differentiableAt (by simp)
        exact (h1.hasFDerivAt.comp_hasDerivAt (qChart y)
          ((hasDerivAt_const (qChart y) s).prodMk (hasDerivAt_id (qChart y)))).differentiableAt
      have h1_fd := hh_q_diff.hasDerivAt.comp_hasFDerivAt y hq_diff.hasFDerivAt
      let ι_y : Vec2 →L[ℝ] Vec2 × (ℝ × ℝ) := (ContinuousLinearMap.id ℝ Vec2).prod 0
      have hemb_y : HasFDerivAt (fun y' : Vec2 => (y', paUBarWit s)) ι_y y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const (paUBarWit s) y)
      have hG_at : DifferentiableAt ℝ (gSmoothParam i) (y, paUBarWit s) :=
        (hG_cd.contDiffAt (hDom_open.mem_nhds ⟨hy_tgt, trivial⟩)).differentiableAt (by simp)
      have h2_fd := hG_at.hasFDerivAt.comp y hemb_y
      have hsmul_fd : HasFDerivAt
          (fun y' : Vec2 => hCurvUBarWit s (qChart y') • gSmoothParam i (y', paUBarWit s))
          _ y :=
        (h1_fd.smul h2_fd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hsmul_fd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (by dsimp [M_K]; positivity) (one_div_nonneg.mpr hs_pos.le)) fun w => ?_
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
      have hι_norm : ‖ι_y w‖ = ‖w‖ := by simp [ι_y, Prod.norm_def]
      have hb1 : ‖hCurvUBarWit s (qChart y) •
          fderiv ℝ (gSmoothParam i) (y, paUBarWit s) (ι_y w)‖ ≤
          ((1 / s) * M_G) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have happ : ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s) (ι_y w)‖ ≤ M_G * ‖w‖ := by
          calc ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s) (ι_y w)‖
              ≤ ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s)‖ * ‖ι_y w‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s)‖ * ‖w‖ := by rw [hι_norm]
            _ ≤ M_G * ‖w‖ := mul_le_mul_of_nonneg_right hG1_le (norm_nonneg w)
        calc |hCurvUBarWit s (qChart y)| * ‖fderiv ℝ (gSmoothParam i) (y, paUBarWit s) (ι_y w)‖
            ≤ (1 / s) * (M_G * ‖w‖) :=
              mul_le_mul hh_abs happ (norm_nonneg _) (one_div_nonneg.mpr hs_pos.le)
          _ = ((1 / s) * M_G) * ‖w‖ := by ring
      have hb2 : ‖(deriv (fun q' => hCurvUBarWit s q') (qChart y) * fderiv ℝ qChart y w) •
          gSmoothParam i (y, paUBarWit s)‖ ≤ ((1 / s) * M_q1 * M_G) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hqw : |fderiv ℝ qChart y w| ≤ M_q1 * ‖w‖ := by
          rw [← Real.norm_eq_abs]
          exact le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right hDq_le (norm_nonneg w))
        have hprod1 : |deriv (fun q' => hCurvUBarWit s q') (qChart y)| * |fderiv ℝ qChart y w| ≤
            (1 / s) * (M_q1 * ‖w‖) :=
          mul_le_mul hh_dq hqw (abs_nonneg _) (one_div_nonneg.mpr hs_pos.le)
        calc (|deriv (fun q' => hCurvUBarWit s q') (qChart y)| * |fderiv ℝ qChart y w|) *
              ‖gSmoothParam i (y, paUBarWit s)‖
            ≤ ((1 / s) * (M_q1 * ‖w‖)) * M_G :=
              mul_le_mul hprod1 hG0_le (norm_nonneg _) (by positivity)
          _ = ((1 / s) * M_q1 * M_G) * ‖w‖ := by ring
      refine le_trans (norm_add_le _ _) ?_
      have h1 : (1 / s) * M_G + (1 / s) * M_q1 * M_G ≤ M_K * (1 / s) := by
        have hcoef : M_G + M_q1 * M_G ≤ M_K := by dsimp [M_K]; nlinarith
        calc (1 / s) * M_G + (1 / s) * M_q1 * M_G
            = (M_G + M_q1 * M_G) * (1 / s) := by ring
          _ ≤ M_K * (1 / s) := mul_le_mul_of_nonneg_right hcoef (one_div_nonneg.mpr hs_pos.le)
      calc ‖hCurvUBarWit s (qChart y) • fderiv ℝ (gSmoothParam i) (y, paUBarWit s) (ι_y w)‖ +
            ‖(deriv (fun q' => hCurvUBarWit s q') (qChart y) * fderiv ℝ qChart y w) •
              gSmoothParam i (y, paUBarWit s)‖
          ≤ ((1 / s) * M_G) * ‖w‖ + ((1 / s) * M_q1 * M_G) * ‖w‖ := add_le_add hb1 hb2
        _ = ((1 / s) * M_G + (1 / s) * M_q1 * M_G) * ‖w‖ := by ring
        _ ≤ (M_K * (1 / s)) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)

lemma hf_CH_regularity_and_riemann_Wit :
    ∀ (i : Fin 2), ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      (∀ ϑ ∈ (eChartS2Wit i).source,
        ContDiffOn ℝ 1 (fun s => fCHWit i u s ϑ) (Set.Ici (4 : ℝ)) ∧
        (∫⁻ s in Set.Ici (4 : ℝ), (‖fCHWit i u s ϑ‖₊ : ℝ≥0∞) ^ 2 < ⊤) ∧
        (∫⁻ s in Set.Ici (4 : ℝ),
          (‖deriv (fun τ => fCHWit i u τ ϑ) s‖₊ : ℝ≥0∞) ^ 2 < ⊤)) ∧
      ∀ K_ang : Set Vec2, IsCompact K_ang → K_ang ⊆ (eChartS2Wit i).target →
        ∃ (c_ab C_ab : ℝ) (a_pos : ℝ → S2Wit → ℝ) (g_grad R_sub : ℝ → ℝ),
          0 < c_ab ∧ c_ab ≤ C_ab ∧
          AEStronglyMeasurable g_grad (volume.restrict (Set.Ici (4 : ℝ))) ∧
          AEStronglyMeasurable R_sub (volume.restrict (Set.Ico (vOfUBar (1 / 2 : ℝ) 4) 0)) ∧
          (∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal ((g_grad s) ^ 2) < ⊤) ∧
          (∫⁻ v in Set.Ico (vOfUBar (1 / 2 : ℝ) 4) 0, ENNReal.ofReal (R_sub v) < ⊤) ∧
          ContinuousOn (fun q : ℝ × Vec2 => a_pos q.1 ((eChartS2Wit i).symm q.2))
            (Set.Ici (4 : ℝ) ×ˢ K_ang) ∧
          ∀ u_bar ≥ (4 : ℝ), ∀ y ∈ K_ang,
            let ϑ := (eChartS2Wit i).symm y
            let v := vOfUBar (1 / 2 : ℝ) u_bar
            let q := ΦWit u v ϑ
            let dv_vec := curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v
            let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ
            let L_vec := dv_vec + ι_tan (bvCollarWit u v ϑ)
            let E₄ := (ΩSqCollarWit u v ϑ)⁻¹ • L_vec
            let gs := gramSchmidtScreenBasis2 (γScreenWit u v) (eChartS2Wit i) ϑ
            let E₁ := ι_tan gs.1
            let E₂ := ι_tan gs.2
            let R_eval := (loweredRiemann gWit.toPseudoRiemannianMetric
              cLCWit hreg_cLCWit htorsion_cLCWit q).eval
            let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
            let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
            let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
            let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
            0 ≤ g_grad u_bar ∧
            0 ≤ R_sub v ∧
            c_ab ≤ a_pos u_bar ϑ ∧ a_pos u_bar ϑ ≤ C_ab ∧
            ‖fCHWit i u u_bar ϑ‖ ≤ C_ab ∧
            ‖deriv (fun τ => fCHWit i u τ ϑ) u_bar‖ ≤ C_ab ∧
            ContDiffAt ℝ 1 (fun y' : Vec2 => fCHWit i u u_bar ((eChartS2Wit i).symm y')) y ∧
            ‖fderiv ℝ (fun y' : Vec2 => fCHWit i u u_bar ((eChartS2Wit i).symm y')) y‖ ≤ g_grad u_bar ∧
            |R₁₁ + R₂₂| ≤ R_sub v ∧
            ‖psi_tf - ((Real.exp (4 * (1 / 2 : ℝ) * u_bar) * a_pos u_bar ϑ : ℝ) : ℂ) *
              fCHWit i u u_bar ϑ‖ ≤ R_sub v := by
  intro i u hu
  constructor
  · intro ϑ hϑ
    let y₀ := eChartS2Wit i ϑ
    have hy₀ : y₀ ∈ (eChartS2Wit i).target := (eChartS2Wit i).map_source hϑ
    have hsymm₀ : (eChartS2Wit i).symm y₀ = ϑ := (eChartS2Wit i).left_inv hϑ
    obtain ⟨M_K, hMK_ge1, hcd_s, hbounds⟩ := fCHWit_compact_bounds i u
      (isCompact_singleton (x := y₀)) (Set.singleton_subset_iff.mpr hy₀)
    have hcd_4 : ContDiffOn ℝ 1 (fun s => fCHWit i u s ϑ) (Set.Ici (4 : ℝ)) := by
      have h1 := (hcd_s y₀ rfl).mono (fun s (hs : 4 ≤ s) => (show (3 : ℝ) < s by linarith))
      rw [hsymm₀] at h1
      exact h1.of_le (by simp)
    have hl2_of_bound : ∀ F : ℝ → ℂ, (∀ s ≥ (4 : ℝ), ‖F s‖ ≤ M_K * (1 / s)) →
        ∫⁻ s in Set.Ici (4 : ℝ), (‖F s‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
      intro F hF
      have hpt : ∀ s ∈ Set.Ici (4 : ℝ),
          (‖F s‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (M_K ^ 2) * ENNReal.ofReal ((1 / s) ^ 2) := by
        intro s hs
        have h1 : (‖F s‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖F s‖ ^ 2) := by
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_pow (norm_nonneg _)]
        rw [h1, ← ENNReal.ofReal_mul (sq_nonneg M_K)]
        apply ENNReal.ofReal_le_ofReal
        have := mul_self_le_mul_self (norm_nonneg _) (hF s hs)
        nlinarith
      calc ∫⁻ s in Set.Ici (4 : ℝ), (‖F s‖₊ : ℝ≥0∞) ^ 2
          ≤ ∫⁻ s in Set.Ici (4 : ℝ),
              ENNReal.ofReal (M_K ^ 2) * ENNReal.ofReal ((1 / s) ^ 2) :=
            setLIntegral_mono' measurableSet_Ici hpt
        _ = ENNReal.ofReal (M_K ^ 2) *
              ∫⁻ s in Set.Ici (4 : ℝ), ENNReal.ofReal ((1 / s) ^ 2) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              ((measurable_const.div measurable_id).pow_const 2))
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_sq_Ici_four_lt_top
    refine ⟨hcd_4, ?_, ?_⟩
    · refine hl2_of_bound _ fun s hs => ?_
      have h := (hbounds s hs y₀ rfl).1
      rwa [hsymm₀] at h
    · refine hl2_of_bound _ fun s hs => ?_
      have h := (hbounds s hs y₀ rfl).2.1
      rwa [hsymm₀] at h
  · intro K_ang hK_comp hK_sub
    obtain ⟨M_K, hMK_ge1, _, hbounds⟩ := fCHWit_compact_bounds i u hK_comp hK_sub
    refine ⟨1, M_K, fun _ _ => 1, fun s => M_K * (1 / s), fun _ => 0,
      zero_lt_one, hMK_ge1,
      (measurable_const.mul (measurable_const.div measurable_id)).aestronglyMeasurable,
      measurable_const.aestronglyMeasurable, ?_, by simp, continuousOn_const, ?_⟩
    · have hpt : ∀ s ∈ Set.Ici (4 : ℝ),
          ENNReal.ofReal ((M_K * (1 / s)) ^ 2) =
            ENNReal.ofReal (M_K ^ 2) * ENNReal.ofReal ((1 / s) ^ 2) := fun s _ => by
        rw [← ENNReal.ofReal_mul (sq_nonneg M_K)]; congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ici hpt]
      have hcm := lintegral_const_mul (μ := volume.restrict (Set.Ici (4 : ℝ)))
        (ENNReal.ofReal (M_K ^ 2))
        (f := fun s : ℝ => ENNReal.ofReal ((1 / s) ^ 2))
        (ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).pow_const 2))
      rw [hcm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_sq_Ici_four_lt_top
    · intro s hs4 y hy
      obtain ⟨hb_val, hb_der, hb_cd, hb_fd⟩ := hbounds s hs4 y hy
      have hs3 : (3 : ℝ) < s := by linarith
      have hs_pos : 0 < s := by linarith
      have h1s_le1 : 1 / s ≤ 1 := div_le_one_of_le₀ (by linarith) hs_pos.le
      let ϑ := (eChartS2Wit i).symm y
      have hϑ_src : ϑ ∈ (eChartS2Wit i).source := (eChartS2Wit i).map_target (hK_sub hy)
      have hv : vOfUBar (1 / 2 : ℝ) s ∈ Set.Ioo (-δ0Wit) 0 := vOfUBar_half_mem hs3
      have htr := (trace_and_psi_tf_ΦWit i hu hv hϑ_src).1
      have hpsi := psi_tf_eq_exp_mul_fCHWit i hu hs3 ϑ
      have hL_simpl : curveVelocity (I := I₄) (fun τ => ΦWit u τ ϑ) (vOfUBar (1 / 2 : ℝ) s) +
          mfderiv I₂ I₄ (fun z => ΦWit u (vOfUBar (1 / 2 : ℝ) s) z) ϑ
            (bvCollarWit u (vOfUBar (1 / 2 : ℝ) s) ϑ) =
          curveVelocity (I := I₄) (fun τ => ΦWit u τ ϑ) (vOfUBar (1 / 2 : ℝ) s) := by
        dsimp [bvCollarWit]; rw [map_zero, add_zero]
      intro ϑ' v q dv_vec ι_tan L_vec E₄ gs E₁ E₂ R_eval R₁₁ R₂₂ R₁₂ psi_tf
      have hE4_eq : E₄ = (ΩSqCollarWit u v ϑ)⁻¹ • dv_vec := by
        dsimp [E₄, L_vec, dv_vec, v, ϑ]; rw [hL_simpl]
      have htr' : R₁₁ + R₂₂ = 0 := by
        dsimp only [R₁₁, R₂₂, R_eval, E₁, E₂, gs, q, ι_tan]; rw [hE4_eq]; exact htr
      refine ⟨by positivity, le_rfl, le_rfl, hMK_ge1,
        le_trans hb_val (by nlinarith), le_trans hb_der (by nlinarith),
        hb_cd, hb_fd, by rw [htr', abs_zero], ?_⟩
      have hpsi' : psi_tf = ((Real.exp (4 * (1 / 2 : ℝ) * s) * 1 : ℝ) : ℂ) * fCHWit i u s ϑ :=
        hpsi
      rw [hpsi', sub_self, norm_zero]

/-! ## Section 5: Packaging `HWit` and Proving `exists_sphericalSpin2_w11_witness` -/

/-- Complete spherical spin-`2` Cauchy-horizon collar structure on `(MWit, gWit, TWit)` over
`(S2Wit, hS2Wit)`. -/
def HWit : SphericalSpin2CauchyHorizon4 gWit TWit hS2Wit where
  ι_S2 := iotaS2Wit
  hS2_round := isUnitRoundTwoSphereEmbedding2_hS2Wit
  u_min := -1
  u_f := 1
  δ₀ := δ0Wit
  κ_minus := 1 / 2
  u_bar0 := 4
  v1_plus := 4
  q_exp := 2
  δ_ang := 1
  hu_lt := by norm_num
  hδ₀_pos := δ0Wit_pos
  hκ_pos := by norm_num
  hu_bar0_ge1 := by norm_num
  hv1_plus_ge1 := by norm_num
  hq_pos := by norm_num
  hδ_ang_pos := by norm_num
  hv_in_collar := by
    dsimp [δ0Wit]
    rw [show (2 * (1 / 2 : ℝ))⁻¹ * Real.exp (-2 * (1 / 2 : ℝ) * 4) = Real.exp (-4) by ring_nf]
    exact Real.exp_lt_exp.mpr (by norm_num)
  collarSet := Set.univ
  hcollar_open := isOpen_univ
  Φ := ΦWit
  u_coord := uCoordWit
  v_coord := vCoordWit
  ϑ_coord := ϑCoordWit
  hΦ_smooth := hΦ_smooth_ΦWit
  hu_smooth := hu_smooth_ΦWit
  hv_smooth := hv_smooth_ΦWit
  hϑ_smooth := hϑ_smooth_ΦWit
  hΦ_mem := fun _ _ _ _ _ => trivial
  hΦ_left_inv := hΦ_left_inv_ΦWit
  hΦ_right_inv := hΦ_right_inv_ΦWit
  Ω_sq := ΩSqCollarWit
  b_v := bvCollarWit
  γ_screen := γScreenWit
  hΩ_pos := hΩ_pos_ΦWit
  hΩ_smooth := hΩ_smooth_ΦWit
  hb_v_smooth := hb_v_smooth_ΦWit
  hγ_symm := hγ_symm_ΦWit
  hγ_pos := hγ_pos_ΦWit
  hγ_smooth := hγ_smooth_ΦWit
  flow_bv := flowBvWit
  hflow_bv_smooth := fun _ _ => contMDiff_snd.contMDiffOn
  hflow_bv_id := fun _ _ _ _ _ => rfl
  hflow_bv_trans := fun _ _ _ _ _ _ _ _ _ => rfl
  hflow_bv_vel := hflow_bv_vel_ΦWit
  hmetric := hmetric_ΦWit
  k_charts := 2
  e_chart := eChartS2Wit
  he_chart_atlas := eChartS2Wit_mem_maximalAtlas
  he_chart_cover := eChartS2Wit_cover
  hchart_regularity := hchart_regularity_ΦWit
  f_mode := fModeWit
  R_gamma := fun _ _ => 0
  hf_mode_meas := hf_mode_meas_Wit
  hR_gamma_meas := measurable_const.aestronglyMeasurable
  hf_mode_l2 := hf_mode_l2_Wit
  hf_mode_blowup := hf_mode_blowup_Wit
  hR_gamma_l2 := by simp
  v_plus := fun u_bar _ => u_bar
  ϑ_eq := fun _ ϑ => ϑ
  Φ_inf := id
  hproj_meas := measurable_id
  hΦ_inf_meas := measurable_id
  hv_plus_c1 := fun _ => contDiffOn_id
  hv_plus_init := fun _ => le_rfl
  hproj_bounds := hproj_bounds_Wit
  C_LC := cLCWit
  hreg_LC := hreg_cLCWit
  htorsion_LC := htorsion_cLCWit
  hcompat_LC := hcompat_cLCWit
  f_CH := fCHWit
  hf_CH_bianchi := hf_CH_bianchi_Wit
  hf_CH_regularity_and_riemann := hf_CH_regularity_and_riemann_Wit

private def τExitWit (s : ℝ) : ℝ :=
  (s - 1) / Real.sqrt (1 + (s - 1) ^ 2)

private lemma contDiff_τExitWit : ContDiff ℝ (⊤ : ℕ∞) τExitWit := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 1 + (s - 1) ^ 2) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 + (s - 1) ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun s =>
      (Real.contDiffAt_sqrt (by positivity)).comp s h1.contDiffAt
  exact (contDiff_id.sub contDiff_const).div hsq fun s =>
    (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma abs_τExitWit_lt_one (s : ℝ) : |τExitWit s| < 1 := by
  dsimp [τExitWit]
  have hpos : 0 < Real.sqrt (1 + (s - 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private lemma hasDerivAt_τExitWit (s : ℝ) :
    HasDerivAt τExitWit ((1 + (s - 1) ^ 2)⁻¹ * (Real.sqrt (1 + (s - 1) ^ 2))⁻¹) s := by
  have hpos : 0 < 1 + (s - 1) ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (1 + (s - 1) ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun τ : ℝ => τ - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have h2 : HasDerivAt (fun τ : ℝ => 1 + (τ - 1) ^ 2) (2 * (s - 1)) s := by
    have h := (h1.pow 2).const_add 1
    exact h.congr_deriv (by dsimp; ring)
  have h3 : HasDerivAt (fun τ : ℝ => Real.sqrt (1 + (τ - 1) ^ 2))
      (2 * (s - 1) / (2 * Real.sqrt (1 + (s - 1) ^ 2))) s := h2.sqrt hpos.ne'
  have hq := h1.div h3 hrt_pos.ne'
  refine hq.congr_deriv ?_
  have hsq : Real.sqrt (1 + (s - 1) ^ 2) ^ 2 = 1 + (s - 1) ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hrt_pos.ne']
  nlinarith [hsq]

private def γExitVecWit (s : ℝ) : Vec4 :=
  joinTimeSpatialCLM4
    ((1 / 2 : ℝ) * τExitWit s,
      (2 + (δ0Wit / 2) * τExitWit s) • EuclideanSpace.single 0 (1 : ℝ))

private lemma rSpatial4_γExitVecWit (s : ℝ) :
    rSpatial4 (γExitVecWit s) = 2 + (δ0Wit / 2) * τExitWit s := by
  have hlt := abs_lt.mp (abs_τExitWit_lt_one s)
  have hδ1 := δ0Wit_lt_one
  have hδ0 := δ0Wit_pos
  have hr_pos : 0 < 2 + (δ0Wit / 2) * τExitWit s := by nlinarith
  dsimp [γExitVecWit]
  rw [joinTimeSpatialCLM4_apply, rSpatial4_eq_norm, spatialProj4_joinTimeSpatial4,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_e0_vec3, mul_one]

private lemma xiSpatial4_γExitVecWit (s : ℝ) :
    xiSpatial4 (γExitVecWit s) = EuclideanSpace.single 0 (1 : ℝ) := by
  have hr := rSpatial4_γExitVecWit s
  have hlt := abs_lt.mp (abs_τExitWit_lt_one s)
  have hr_pos : 0 < 2 + (δ0Wit / 2) * τExitWit s := by
    nlinarith [δ0Wit_pos, δ0Wit_lt_one]
  dsimp [xiSpatial4]
  rw [hr]
  dsimp [γExitVecWit]
  rw [joinTimeSpatialCLM4_apply, spatialProj4_joinTimeSpatial4,
    inv_smul_smul₀ hr_pos.ne']

private lemma γExitVecWit_mem_ext (s : ℝ) : γExitVecWit s ∈ (shellOpenExt : Set Vec4) := by
  have hlt := abs_lt.mp (abs_τExitWit_lt_one s)
  have h0 : (γExitVecWit s) 0 = (1 / 2 : ℝ) * τExitWit s := by
    dsimp [γExitVecWit]; rw [joinTimeSpatialCLM4_apply, joinTimeSpatial4_zero_coord]
  rw [shellOpenExt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; linarith
  · rw [h0]; linarith
  · rw [rSpatial4_γExitVecWit]; nlinarith [δ0Wit_pos]
  · rw [rSpatial4_γExitVecWit]; nlinarith [δ0Wit_pos]

private def γExitExtWit (s : ℝ) : MExtWit :=
  ⟨γExitVecWit s, γExitVecWit_mem_ext s⟩

private lemma contMDiff_γExitExtWit : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γExitExtWit := by
  have hvec_cd : ContDiff ℝ (⊤ : ℕ∞) γExitVecWit :=
    joinTimeSpatialCLM4.contDiff.comp
      ((contDiff_const.mul contDiff_τExitWit).prodMk
        ((contDiff_const.add (contDiff_const.mul contDiff_τExitWit)).smul contDiff_const))
  exact contMDiff_codRestrict_opens_wit shellOpenExt hvec_cd.contMDiff γExitVecWit_mem_ext

private lemma deriv_γExitVecWit (s : ℝ) :
    let dτ := (1 + (s - 1) ^ 2)⁻¹ * (Real.sqrt (1 + (s - 1) ^ 2))⁻¹
    deriv γExitVecWit s =
      joinTimeSpatialCLM4 ((1 / 2 : ℝ) * dτ, (δ0Wit / 2 * dτ) • EuclideanSpace.single 0 (1 : ℝ)) := by
  intro dτ
  have hd1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * τExitWit t) ((1 / 2 : ℝ) * dτ) s :=
    (hasDerivAt_τExitWit s).const_mul (1 / 2 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ => (2 + (δ0Wit / 2) * τExitWit t) •
      (EuclideanSpace.single 0 (1 : ℝ) : Vec3))
      ((δ0Wit / 2 * dτ) • EuclideanSpace.single 0 (1 : ℝ)) s := by
    have h := (((hasDerivAt_τExitWit s).const_mul (δ0Wit / 2)).const_add 2).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : Vec3)
    simpa using h
  exact (joinTimeSpatialCLM4.hasFDerivAt.comp_hasDerivAt s (hd1.prodMk hd2)).deriv

theorem horizonPointExtWit_mem_futureBoundary :
    horizonPointExtWit ∈ sphericalComponentFutureBoundary4 gWit TWit HWit gExtWit ιWit := by
  refine ⟨horizonPointExtWit_notMem_range,
    γExitExtWit, {y : MExtWit | (y : Vec4) 0 < (1 / 2 : ℝ)}, 0, 1 / 2,
    contMDiff_γExitExtWit, ?_, ?_, ?_, ⟨le_rfl, zero_lt_one⟩, by norm_num [HWit],
    ?_, ?_, ?_, ?_⟩
  · -- `γExitExtWit 1 = horizonPointExtWit`
    apply Subtype.ext
    have hτ1 : τExitWit 1 = 0 := by simp [τExitWit]
    dsimp [γExitExtWit, γExitVecWit, horizonPointExtWit]
    rw [hτ1, mul_zero, mul_zero, add_zero, joinTimeSpatialCLM4_apply]
  · -- `IsOpen U_ext`
    exact isOpen_lt ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
      continuous_const
  · -- `horizonPointExtWit ∈ U_ext`
    change (horizonPointExtWit : Vec4) 0 < 1 / 2
    rw [show (horizonPointExtWit : Vec4) =
      joinTimeSpatial4 0 ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) from rfl,
      joinTimeSpatial4_zero_coord]
    norm_num
  · -- Future-timelike velocity `g_ext(γ'(s), γ'(s)) < 0` on `[0, 1]`
    intro s _
    have hvel : (curveVelocity (I := I₄) γExitExtWit s : Vec4) = deriv γExitVecWit s :=
      curveVelocity_val_opens (contMDiff_γExitExtWit s)
    let dτ := (1 + (s - 1) ^ 2)⁻¹ * (Real.sqrt (1 + (s - 1) ^ 2))⁻¹
    have hdτ_pos : 0 < dτ := by dsimp [dτ]; positivity
    have hdv_eq : dvCLM4 (γExitVecWit s) (deriv γExitVecWit s) = (δ0Wit / 2) * dτ := by
      rw [dvCLM4_apply, xiSpatial4_γExitVecWit, deriv_γExitVecWit,
        joinTimeSpatialCLM4_apply, spatialProj4_joinTimeSpatial4,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_e0_vec3]
      ring
    have hvp_eq : vPerpCLM4 (γExitVecWit s) (deriv γExitVecWit s) = 0 := by
      rw [vPerpCLM4_apply, xiSpatial4_γExitVecWit, deriv_γExitVecWit,
        joinTimeSpatialCLM4_apply, spatialProj4_joinTimeSpatial4,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_e0_vec3]
      simp
    have h0_eq : (deriv γExitVecWit s) 0 = (1 / 2 : ℝ) * dτ := by
      rw [deriv_γExitVecWit, joinTimeSpatialCLM4_apply, joinTimeSpatial4_zero_coord]
    change formHalfWit (γExitVecWit s) (-|rSpatial4 (γExitVecWit s) - 2|)
      (curveVelocity (I := I₄) γExitExtWit s : Vec4)
      (curveVelocity (I := I₄) γExitExtWit s : Vec4) < 0
    rw [hvel, formHalfWit_apply, h0_eq, hdv_eq, hvp_eq, map_zero, add_zero]
    have hv_abs : |rSpatial4 (γExitVecWit s) - 2| < δ0Wit :=
      abs_r_sub_two_lt_δ0Wit_of_mem_ext (γExitVecWit_mem_ext s)
    have hΩ_pos : 0 < omegaSqWit (-|rSpatial4 (γExitVecWit s) - 2|)
        (xiSpatial4 (γExitVecWit s)) :=
      lt_of_lt_of_le (by norm_num)
        (omegaSqWit_bounds (by linarith) (neg_nonpos.mpr (abs_nonneg _))
          (xiSpatial4_mem_sphere (rSpatial4_pos_of_mem_ext (γExitVecWit_mem_ext s)))).1
    have hprod_pos : 0 < (1 / 2 : ℝ) * dτ * ((δ0Wit / 2) * dτ) +
        (δ0Wit / 2) * dτ * ((1 / 2 : ℝ) * dτ) := by
      have := δ0Wit_pos; positivity
    nlinarith
  · -- For `s ∈ [0, 1)`, `γ s = ιWit x` and `g_ext(dι(T x), γ'(s)) < 0`
    intro s hs
    have hτ_neg : τExitWit s < 0 :=
      div_neg_of_neg_of_pos (by linarith [hs.2]) (Real.sqrt_pos.mpr (by positivity))
    have hr_lt2 : rSpatial4 (γExitVecWit s) < 2 := by
      rw [rSpatial4_γExitVecWit]; nlinarith [δ0Wit_pos]
    have hmem_M : γExitVecWit s ∈ (shellOpenM : Set Vec4) := by
      have hext := γExitVecWit_mem_ext s
      exact ⟨hext.1, hext.2.1, hext.2.2.1, hr_lt2⟩
    let x : MWit := ⟨γExitVecWit s, hmem_M⟩
    refine ⟨x, Subtype.ext rfl, ?_⟩
    have hvel : (curveVelocity (I := I₄) γExitExtWit s : Vec4) = deriv γExitVecWit s :=
      curveVelocity_val_opens (contMDiff_γExitExtWit s)
    have hι_T : (mfderiv I₄ I₄ ιWit x (TWit.field x) : Vec4) =
        basisVec4 0 + joinTimeSpatial4 0 (EuclideanSpace.single 0 (1 : ℝ)) := by
      rw [mfderiv_ιWit_apply]
      dsimp [TWit, x]
      rw [xiSpatial4_γExitVecWit]
    let dτ := (1 + (s - 1) ^ 2)⁻¹ * (Real.sqrt (1 + (s - 1) ^ 2))⁻¹
    have hdτ_pos : 0 < dτ := by dsimp [dτ]; positivity
    have hdv_vel : dvCLM4 (γExitVecWit s) (deriv γExitVecWit s) = (δ0Wit / 2) * dτ := by
      rw [dvCLM4_apply, xiSpatial4_γExitVecWit, deriv_γExitVecWit,
        joinTimeSpatialCLM4_apply, spatialProj4_joinTimeSpatial4,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_e0_vec3]
      ring
    have hvp_vel : vPerpCLM4 (γExitVecWit s) (deriv γExitVecWit s) = 0 := by
      rw [vPerpCLM4_apply, xiSpatial4_γExitVecWit, deriv_γExitVecWit,
        joinTimeSpatialCLM4_apply, spatialProj4_joinTimeSpatial4,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_e0_vec3]
      simp
    have h0_vel : (deriv γExitVecWit s) 0 = (1 / 2 : ℝ) * dτ := by
      rw [deriv_γExitVecWit, joinTimeSpatialCLM4_apply, joinTimeSpatial4_zero_coord]
    let T_vec : Vec4 := basisVec4 0 + joinTimeSpatial4 0 (EuclideanSpace.single 0 (1 : ℝ))
    have h0_T : T_vec 0 = 1 := by
      dsimp [T_vec]; simp [basisVec4_apply]
    have hsp_T : spatialProj4 T_vec = EuclideanSpace.single 0 (1 : ℝ) := by
      rw [← spatialProjCLM4_apply]
      dsimp [T_vec]
      rw [map_add, spatialProjCLM4_apply, spatialProjCLM4_apply, spatialProj4_joinTimeSpatial4]
      have hb0 : spatialProj4 (basisVec4 0) = 0 := by
        ext k; fin_cases k <;> simp [spatialProj4, basisVec4]
      rw [hb0, zero_add]
    have hdv_T : dvCLM4 (γExitVecWit s) T_vec = 1 := by
      rw [dvCLM4_apply, xiSpatial4_γExitVecWit, hsp_T, real_inner_self_eq_norm_sq, norm_e0_vec3]
      norm_num
    change formHalfWit (γExitVecWit s) (-|rSpatial4 (γExitVecWit s) - 2|)
      (mfderiv I₄ I₄ ιWit x (TWit.field x) : Vec4)
      (curveVelocity (I := I₄) γExitExtWit s : Vec4) < 0
    rw [hvel, hι_T, formHalfWit_apply, h0_T, hdv_T, h0_vel, hdv_vel, hvp_vel,
      map_zero, add_zero]
    have hv_abs : |rSpatial4 (γExitVecWit s) - 2| < δ0Wit :=
      abs_r_sub_two_lt_δ0Wit_of_mem_ext (γExitVecWit_mem_ext s)
    have hΩ_pos : 0 < omegaSqWit (-|rSpatial4 (γExitVecWit s) - 2|)
        (xiSpatial4 (γExitVecWit s)) :=
      lt_of_lt_of_le (by norm_num)
        (omegaSqWit_bounds (by linarith) (neg_nonpos.mpr (abs_nonneg _))
          (xiSpatial4_mem_sphere (rSpatial4_pos_of_mem_ext (γExitVecWit_mem_ext s)))).1
    have hprod_pos : 0 < 1 * ((δ0Wit / 2) * dτ) + 1 * ((1 / 2 : ℝ) * dτ) := by
      have := δ0Wit_pos; positivity
    nlinarith
  · -- `γ s ∈ U_ext` for `s ∈ [0, 1)`
    intro s _
    change (γExitVecWit s) 0 < 1 / 2
    dsimp [γExitVecWit]
    rw [joinTimeSpatialCLM4_apply, joinTimeSpatial4_zero_coord]
    have hlt := (abs_lt.mp (abs_τExitWit_lt_one s)).2
    linarith
  · -- `connectedComponentIn (U_ext ∩ Set.range ιWit) (γ 0) ⊆ ιWit '' {q ∈ collarSet | u_coord q ≤ 1 / 2}`
    intro y hy
    have hy_mem : y ∈ {z : MExtWit | (z : Vec4) 0 < (1 / 2 : ℝ)} ∩ Set.range ιWit :=
      connectedComponentIn_subset _ _ hy
    rcases hy_mem with ⟨hu_lt, q, rfl⟩
    exact ⟨q, ⟨trivial, le_of_lt hu_lt⟩, rfl⟩

/-- **Part 3 (`exists_sphericalSpin2_w11_witness`)** of
`Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`: explicit globally hyperbolic 4D
Lorentzian spacetime `(MWit, gWit, TWit)` over `(S2Wit, hS2Wit)` with collar `HWit` and proper
`C⁰ ∩ W^{1,1}_loc` (`s = 1`) Lorentzian extension `(MExtWit, gExtWit, ιWit)` whose
`sphericalComponentFutureBoundary4` is nonempty. -/
public theorem exists_sphericalSpin2_w11_witness :
    ∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold I₄ ∞ M)
          (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
          (S2 : Type) (tsS : TopologicalSpace S2),
          letI : TopologicalSpace S2 := tsS
          ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
            (_ : ConnectedSpace S2) (_ : CompactSpace S2)
            (csS : ChartedSpace Vec2 S2),
            letI : ChartedSpace Vec2 S2 := csS
            ∃ (_ : IsManifold I₂ ∞ S2)
              (msS : MeasurableSpace S2),
              letI : MeasurableSpace S2 := msS
              ∃ (_ : BorelSpace S2)
                (h_S2 : PseudoRiemannianMetric I₂ S2)
                (H : SphericalSpin2CauchyHorizon4 g T h_S2)
                (M_ext : Type) (tsE : TopologicalSpace M_ext),
                letI : TopologicalSpace M_ext := tsE
                ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
                  letI : ChartedSpace Vec4 M_ext := csE
                  ∃ (_ : IsManifold I₄ ∞ M_ext) (_ : ConnectedSpace M_ext)
                    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
                    IsGloballyHyperbolicSpacetime4 g T ∧
                    IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) g g_ext ι ∧
                    (sphericalComponentFutureBoundary4 g T H g_ext ι).Nonempty := by
  refine ⟨MWit, inferInstance, inferInstance, inferInstance, inferInstance,
    gWit, TWit, S2Wit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hS2Wit, HWit,
    MExtWit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, gExtWit, ιWit,
    isGloballyHyperbolic_gWit, isProperC0W11_gExtWit,
    ⟨horizonPointExtWit, horizonPointExtWit_mem_futureBoundary⟩⟩

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
