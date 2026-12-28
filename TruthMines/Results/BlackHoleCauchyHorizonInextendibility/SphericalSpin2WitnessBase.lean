module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TruthMines.Core.Geometry.Lorentzian.AtlasReference
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GlobalMaximum
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement
public import TruthMines.Results.StrongCosmicCensorship.ReflectionExtension

/-!
# Base Geometry and Raychaudhuri-Balanced Profiles for the Spherical Spin-`2` `W^{1,1}_loc` Witness

Constructs the unit round 2-sphere `(S2Wit, hS2Wit)` with its isometric embedding into `ℝ³` and
two-chart stereographic cover, the smooth `sinhc` kernel via complex removable singularity of
`dslope Complex.sinh 0`, and the closed-form elementary Raychaudhuri-balanced profile functions
`(psiWit, alphaWit)` solving `2 ∂_v² α + ½ (1 - z²)² (ψ'(v))² = 0` identically on `(-e⁻³, 0)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators NNReal ENNReal RealInnerProductSpace

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ### 1. Unit Round 2-Sphere `S2Wit` and Pullback Bilinear Section Smoothness -/

/-- Unit 2-sphere `S² = Metric.sphere (0 : Vec3) 1 ⊂ ℝ³`. -/
abbrev S2Wit : Type := Metric.sphere (0 : Vec3) 1

instance instFactFinrankVec3 : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨@finrank_euclideanSpace_fin ℝ _ 3⟩

instance instConnectedSpaceS2Wit : ConnectedSpace S2Wit :=
  Subtype.connectedSpace
    (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, @finrank_euclideanSpace_fin ℝ _ 3]; norm_num)
      (0 : Vec3) zero_le_one)

instance instIsManifoldS2Wit : IsManifold I₂ ∞ S2Wit :=
  letI : IsManifold (𝓡 2) ω S2Wit := inferInstance
  @IsManifold.of_le ℝ _ Vec2 _ _ Vec2 _ I₂ S2Wit _ _ ∞ ω (by simp) inferInstance

/-- Isometric inclusion `ι_S2 : S2Wit → Vec3`. -/
def iotaS2Wit (ϑ : S2Wit) : Vec3 := ϑ.1

lemma contMDiff_iotaS2Wit : ContMDiff I₂ 𝓘(ℝ, Vec3) ∞ iotaS2Wit :=
  contMDiff_coe_sphere (E := Vec3) (n := 2) (m := ∞)

/-- Ambient differential `dι_S2 : T_ϑ S2Wit →L[ℝ] Vec3`. -/
def dIotaS2Wit (ϑ : S2Wit) : TangentSpace I₂ ϑ →L[ℝ] Vec3 :=
  mvfderiv I₂ iotaS2Wit ϑ

lemma dIotaS2Wit_apply (ϑ : S2Wit) (w : TangentSpace I₂ ϑ) :
    dIotaS2Wit ϑ w = mfderiv I₂ 𝓘(ℝ, Vec3) iotaS2Wit ϑ w := rfl

lemma injective_dIotaS2Wit (ϑ : S2Wit) :
    Function.Injective (dIotaS2Wit ϑ) :=
  injective_mvfderiv_subtypeVal_sphere (E := Vec3) (n := 2) ϑ

lemma injective_mfderiv_iotaS2Wit (ϑ : S2Wit) :
    Function.Injective (mfderiv I₂ 𝓘(ℝ, Vec3) iotaS2Wit ϑ) :=
  injective_dIotaS2Wit ϑ

lemma inner_iotaS2Wit_dIotaS2Wit_self (ϑ : S2Wit) (w : TangentSpace I₂ ϑ) :
    ⟪iotaS2Wit ϑ, dIotaS2Wit ϑ w⟫ = 0 := by
  have hmem : dIotaS2Wit ϑ w ∈ (ℝ ∙ (ϑ : Vec3))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (E := Vec3) (n := 2) ϑ]
    exact ⟨w, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem

lemma norm_iotaS2Wit_sq (ϑ : S2Wit) :
    (iotaS2Wit ϑ 0) ^ 2 + (iotaS2Wit ϑ 1) ^ 2 + (iotaS2Wit ϑ 2) ^ 2 = 1 := by
  have h1 : ‖(ϑ : Vec3)‖ = 1 := norm_eq_of_mem_sphere ϑ
  have hsq : ‖(ϑ : Vec3)‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_three, iotaS2Wit, Real.norm_eq_abs, sq_abs] using hsq

/-- Trivialization of `dIotaS2Wit` against `trivializationAt` on `S2Wit`. -/
lemma dIotaS2Wit_comp_symmL (ϑ₀ ϑ : S2Wit)
    (hϑ : ϑ ∈ (chartAt Vec2 ϑ₀).source) :
    (dIotaS2Wit ϑ).comp ((trivializationAt Vec2 (TangentSpace I₂) ϑ₀).symmL ℝ ϑ) =
      fderiv ℝ (iotaS2Wit ∘ (chartAt Vec2 ϑ₀).symm) (chartAt Vec2 ϑ₀ ϑ) := by
  let c := chartAt Vec2 ϑ₀
  have hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2Wit := IsManifold.chart_mem_maximalAtlas ϑ₀
  have hbq : ϑ ∈ (trivializationAt Vec2 (TangentSpace I₂) ϑ₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hϑ
  let t := trivializationAt Vec2 (TangentSpace I₂) ϑ₀
  let e := t.continuousLinearEquivAt ℝ ϑ hbq
  have hj : mvfderiv I₂ c ϑ = e.toContinuousLinearMap :=
    (AtlasConnection.mvfderiv_chart_trivialization ϑ₀ ϑ hϑ).trans
      (t.coe_continuousLinearEquivAt_eq' hbq).symm
  ext v i
  have hfield : t.symmL ℝ ϑ v = AtlasChart.field c v ϑ := by
    rw [(t.symm_continuousLinearEquivAt_eq' hbq).symm]
    apply e.injective
    change e (e.symm v) = e.toContinuousLinearMap (AtlasChart.field c v ϑ)
    rw [e.apply_symm_apply, ← hj]
    exact (AtlasChart.push_field c hc v hϑ).symm
  change (dIotaS2Wit ϑ (t.symmL ℝ ϑ v)) i =
    (fderiv ℝ (iotaS2Wit ∘ c.symm) (c ϑ) v) i
  rw [hfield]
  exact congrArg (fun x : Vec3 => x i) (AtlasChart.rate c hc hϑ iotaS2Wit v)

/-- General smoothness criterion for covariant `(0, 2)` tensor sections on `S2Wit` pulled back from
smooth ambient bilinear forms `B : P → Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ` along `pS : P → S2Wit`. -/
lemma contMDiffOn_pullbackBilinS2
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {U : Set P} (hU : IsOpen U)
    {pS : P → S2Wit} (hpS : ContMDiffOn IP I₂ ∞ pS U)
    {B : P → Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ}
    (hB : ∀ u v : Vec3, ContMDiffOn IP 𝓘(ℝ, ℝ) ∞ (fun p => B p u v) U) :
    ContMDiffOn IP ((I₂).prod 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)) ∞
      (fun p : P =>
        TotalSpace.mk'
          (E := fun ϑ : S2Wit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ)
          (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) (pS p)
          ((B p).bilinearComp (dIotaS2Wit (pS p)) (dIotaS2Wit (pS p)))) U := by
  intro p₀ hp₀
  let sec : P → TotalSpace (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)
      (fun ϑ : S2Wit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ) := fun p =>
    TotalSpace.mk'
      (E := fun ϑ : S2Wit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ)
      (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) (pS p)
      ((B p).bilinearComp (dIotaS2Wit (pS p)) (dIotaS2Wit (pS p)))
  refine ((contMDiffAt_totalSpace (f := sec) (x₀ := p₀)).mpr
    ⟨(hpS p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀), ?_⟩).contMDiffWithinAt
  let ϑ₀ := pS p₀
  let c := chartAt Vec2 ϑ₀
  have hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2Wit := IsManifold.chart_mem_maximalAtlas ϑ₀
  have hF_cd : ContDiffOn ℝ ∞ (fun y : Vec2 => fderiv ℝ (iotaS2Wit ∘ c.symm) y) c.target := by
    have hcomp : ContDiffOn ℝ ∞ (iotaS2Wit ∘ c.symm) c.target := by
      intro y hy
      exact ((contMDiff_iotaS2Wit (c.symm y)).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt
    exact hcomp.fderiv_of_isOpen c.open_target (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hcpS_at : ContMDiffAt IP I₂ ∞ (c ∘ pS) p₀ :=
    (contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source Vec2 ϑ₀)).comp p₀
      ((hpS p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀))
  have hL_at : ContMDiffAt IP 𝓘(ℝ, Vec2 →L[ℝ] Vec3) ∞
      (fun p => fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p))) p₀ :=
    ((hF_cd.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source Vec2 ϑ₀)))).contMDiffAt).comp
      p₀ hcpS_at
  let G : P → Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ := fun p =>
    (B p).bilinearComp
      (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)))
      (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)))
  have hG_entry : ∀ u v : Vec2, ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ (fun p => G p u v) p₀ := by
    intro u v
    have hLu : ContMDiffAt IP 𝓘(ℝ, Vec3) ∞ (fun p => fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) u) p₀ :=
      (ContinuousLinearMap.apply ℝ Vec3 u).contDiff.contMDiff.contMDiffAt.comp p₀ hL_at
    have hLv : ContMDiffAt IP 𝓘(ℝ, Vec3) ∞ (fun p => fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) v) p₀ :=
      (ContinuousLinearMap.apply ℝ Vec3 v).contDiff.contMDiff.contMDiffAt.comp p₀ hL_at
    have hsum : (fun p => G p u v) = fun p =>
        ∑ i : Fin 3, ∑ j : Fin 3,
          (EuclideanSpace.proj i (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) u) *
           EuclideanSpace.proj j (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) v)) *
          B p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      funext p
      dsimp [G, ContinuousLinearMap.bilinearComp]
      conv_lhs =>
        rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 3) ℝ)
              (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) u),
            ← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 3) ℝ)
              (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) v)]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
    have hi : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞
        (fun p => EuclideanSpace.proj i (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) u)) p₀ :=
      (EuclideanSpace.proj i).contDiff.contMDiff.contMDiffAt.comp p₀ hLu
    have hj : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞
        (fun p => EuclideanSpace.proj j (fderiv ℝ (iotaS2Wit ∘ c.symm) (c (pS p)) v)) p₀ :=
      (EuclideanSpace.proj j).contDiff.contMDiff.contMDiffAt.comp p₀ hLv
    exact (hi.mul hj).mul ((hB _ _ p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀))
  have hG_at : ContMDiffAt IP 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) ∞ G p₀ := by
    have hG_decomp : G = fun p =>
        ∑ a : Fin 2, ∑ b : Fin 2,
          G p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) •
            ((EuclideanSpace.proj a : Vec2 →L[ℝ] ℝ).smulRight
              (EuclideanSpace.proj b : Vec2 →L[ℝ] ℝ)) := by
      funext p
      ext u v
      conv_lhs =>
        rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 2) ℝ) u,
            ← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 2) ℝ) v]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hG_decomp]
    exact ContMDiffAt.sum fun a _ => ContMDiffAt.sum fun b _ =>
      (hG_entry _ _).smul contMDiffAt_const
  refine hG_at.congr_of_eventuallyEq ?_
  have hpS_cont : ContinuousAt pS p₀ :=
    ((hpS p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀)).continuousAt
  filter_upwards [hpS_cont.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source Vec2 ϑ₀))] with p hp
  ext u v
  simp [sec, ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply,
    Trivialization.linearMapAt_apply]
  split_ifs with hcond
  · have htriv := dIotaS2Wit_comp_symmL ϑ₀ (pS p) hp
    have hu := DFunLike.congr_fun htriv u
    have hv := DFunLike.congr_fun htriv v
    dsimp [G, ContinuousLinearMap.bilinearComp] at hu hv ⊢
    rw [hu, hv]
  · exact False.elim (hcond ⟨hp, mem_univ _⟩)

/-- Unit round Riemannian metric `h_S2` on `S2Wit` induced by `ℝ³`. -/
def hS2Wit : PseudoRiemannianMetric I₂ S2Wit where
  form ϑ := (innerSL ℝ (E := Vec3)).bilinearComp (dIotaS2Wit ϑ) (dIotaS2Wit ϑ)
  smooth_form := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_pullbackBilinS2 isOpen_univ contMDiff_id.contMDiffOn
      (fun _ _ => contMDiffOn_const)
  symmetric _ u v := by
    change ⟪dIotaS2Wit _ u, dIotaS2Wit _ v⟫ = ⟪dIotaS2Wit _ v, dIotaS2Wit _ u⟫
    exact real_inner_comm _ _
  nondegenerate ϑ w₁ w₂ h := by
    have h0 : ⟪dIotaS2Wit ϑ (w₁ - w₂), dIotaS2Wit ϑ (w₁ - w₂)⟫ = 0 := by
      have h1 := DFunLike.congr_fun h (w₁ - w₂)
      change ⟪dIotaS2Wit ϑ w₁, dIotaS2Wit ϑ (w₁ - w₂)⟫ =
        ⟪dIotaS2Wit ϑ w₂, dIotaS2Wit ϑ (w₁ - w₂)⟫ at h1
      have hsub : ⟪dIotaS2Wit ϑ (w₁ - w₂), dIotaS2Wit ϑ (w₁ - w₂)⟫ =
          ⟪dIotaS2Wit ϑ w₁, dIotaS2Wit ϑ (w₁ - w₂)⟫ -
            ⟪dIotaS2Wit ϑ w₂, dIotaS2Wit ϑ (w₁ - w₂)⟫ := by
        rw [← inner_sub_left, ← map_sub]
      rw [hsub, h1, sub_self]
    exact sub_eq_zero.mp (injective_dIotaS2Wit ϑ
      ((inner_self_eq_zero.mp h0).trans (map_zero (dIotaS2Wit ϑ)).symm))

lemma isUnitRoundTwoSphereEmbedding2_hS2Wit :
    IsUnitRoundTwoSphereEmbedding2 hS2Wit iotaS2Wit :=
  ⟨contMDiff_iotaS2Wit, Subtype.val_injective, Subtype.range_coe,
   injective_mfderiv_iotaS2Wit,
   fun ϑ w₁ w₂ => by change ⟪dIotaS2Wit ϑ w₁, dIotaS2Wit ϑ w₂⟫ = _; rfl⟩

/-- North and South poles `(0, 0, ±1) ∈ S2Wit`. -/
def northPoleS2Wit : S2Wit :=
  ⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩

def southPoleS2Wit : S2Wit :=
  ⟨EuclideanSpace.single 2 (-1 : ℝ), by simp⟩

lemma northPoleS2Wit_ne_southPoleS2Wit : northPoleS2Wit ≠ southPoleS2Wit := by
  intro h
  have h2 := congrArg (fun p : S2Wit => (p : Vec3) 2) h
  simp [northPoleS2Wit, southPoleS2Wit] at h2
  linarith

/-- Two-chart stereographic maximal-atlas cover of `S2Wit`. -/
def eChartS2Wit (i : Fin 2) : OpenPartialHomeomorph S2Wit Vec2 :=
  if i.val = 0 then stereographic' 2 northPoleS2Wit else stereographic' 2 southPoleS2Wit

lemma eChartS2Wit_mem_maximalAtlas (i : Fin 2) :
    eChartS2Wit i ∈ IsManifold.maximalAtlas I₂ ∞ S2Wit := by
  apply IsManifold.subset_maximalAtlas
  fin_cases i
  · exact ⟨northPoleS2Wit, rfl⟩
  · exact ⟨southPoleS2Wit, rfl⟩

lemma eChartS2Wit_cover : (⋃ i : Fin 2, (eChartS2Wit i).source) = Set.univ := by
  ext ϑ
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h : ϑ = northPoleS2Wit
  · refine ⟨1, ?_⟩
    subst h
    simp [eChartS2Wit, northPoleS2Wit_ne_southPoleS2Wit]
  · refine ⟨0, ?_⟩
    simp [eChartS2Wit, h]

/-! ### 2. Smooth `sinhc` Kernel and Raychaudhuri-Balanced Collar Profiles -/

/-- Entire `C^∞` hyperbolic quotient `sinhc(r) = sinh r / r` (`sinhc(0) = 1`) via `dslope`. -/
def sinhcReal (r : ℝ) : ℝ :=
  dslope Real.sinh 0 r

lemma mul_sinhcReal (r : ℝ) : r * sinhcReal r = Real.sinh r := by
  simpa [sinhcReal] using sub_smul_dslope_of_zero Real.sinh_zero r

lemma sinhcReal_eq_complex_re (r : ℝ) :
    sinhcReal r = (dslope Complex.sinh 0 (r : ℂ)).re := by
  by_cases hr : r = 0
  · subst hr
    have h1 : deriv Real.sinh 0 = 1 := by simp [(Real.hasDerivAt_sinh 0).deriv]
    have h2 : deriv Complex.sinh 0 = 1 := by simp [(Complex.hasDerivAt_sinh 0).deriv]
    simp [sinhcReal, dslope_same, h1, h2]
  · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [sinhcReal, dslope_of_ne _ hr, dslope_of_ne _ hrc]
    simp [slope, Real.sinh_zero, Complex.sinh_zero, ← Complex.ofReal_sinh,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]

lemma contDiff_sinhcReal : ContDiff ℝ (⊤ : ℕ∞) sinhcReal := by
  have hd_c : Differentiable ℂ (dslope Complex.sinh 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr Complex.differentiable_sinh.differentiableOn
  have hcd_c : ContDiff ℂ (⊤ : ℕ∞) (dslope Complex.sinh 0) := hd_c.contDiff
  have hcd_r : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (dslope Complex.sinh 0 (r : ℂ)).re) :=
    Complex.reCLM.contDiff.comp (hcd_c.restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff)
  simpa [funext sinhcReal_eq_complex_re] using hcd_r

/-- Witness collar parameters: `u ∈ (-1, 1)`, `δ₀ = e⁻³`, `κ_- = 1/2`, `u_bar0 = v1_plus = 4`,
`q_exp = 2`, `δ_ang = 1`. -/
def δ0Wit : ℝ := Real.exp (-3)
def uMinWit : ℝ := -1
def uFWit : ℝ := 1
def κMinusWit : ℝ := 1 / 2
def uBar0Wit : ℝ := 4
def qExpWit : ℝ := 2

lemma δ0Wit_pos : 0 < δ0Wit := Real.exp_pos (-3)

lemma δ0Wit_lt_one : δ0Wit < 1 := by
  unfold δ0Wit
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- Logarithmic variable `w(v) = 1 - log(-v) > 4` on `v ∈ (-e⁻³, 0)`. -/
def wLogWit (v : ℝ) : ℝ := 1 - Real.log (-v)

lemma wLogWit_gt_four {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    4 < wLogWit v := by
  have hnv_pos : 0 < -v := neg_pos.mpr hv_hi
  have hnv_lt : -v < Real.exp (-3) := by unfold δ0Wit at hv_lo; linarith
  have hlog : Real.log (-v) < -3 := by
    rw [← Real.log_exp (-3)]
    exact Real.log_lt_log hnv_pos hnv_lt
  unfold wLogWit; linarith

/-- Elementary antiderivative `F_psi(t) = (1/4) * (-t / (t² + 3) - (π / (2√3) - arctan(t / √3) / √3))`
satisfying `F_psi'(t) = t² / (2 (t² + 3)²)` and `lim_{t → +∞} F_psi(t) = 0`. -/
def fPsiAux (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    (-t / (t ^ 2 + 3) -
      (Real.pi / (2 * Real.sqrt 3) - (Real.sqrt 3)⁻¹ * Real.arctan (t / Real.sqrt 3)))

lemma hasDerivAt_fPsiAux (t : ℝ) :
    HasDerivAt fPsiAux (t ^ 2 / (2 * (t ^ 2 + 3) ^ 2)) t := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden_pos : 0 < t ^ 2 + 3 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ => -x / (x ^ 2 + 3))
      ((-(1 : ℝ) * (t ^ 2 + 3) - (-t) * (2 * t)) / (t ^ 2 + 3) ^ 2) t := by
    have hnum : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hden : HasDerivAt (fun x : ℝ => x ^ 2 + 3) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const (3 : ℝ))
    exact hnum.div hden hden_pos.ne'
  have hd2 : HasDerivAt (fun x : ℝ => (Real.sqrt 3)⁻¹ * Real.arctan (x / Real.sqrt 3))
      ((Real.sqrt 3)⁻¹ * (1 / (1 + (t / Real.sqrt 3) ^ 2) * (Real.sqrt 3)⁻¹)) t := by
    have hlin : HasDerivAt (fun x : ℝ => x / Real.sqrt 3) (Real.sqrt 3)⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (Real.sqrt 3)⁻¹
    exact (hlin.arctan).const_mul (Real.sqrt 3)⁻¹
  have hd_comb := (hd1.sub ((hasDerivAt_const t (Real.pi / (2 * Real.sqrt 3))).sub hd2)).const_mul
    (1 / 4 : ℝ)
  refine hd_comb.congr_deriv ?_
  have h1 : (Real.sqrt 3)⁻¹ * (1 / (1 + (t / Real.sqrt 3) ^ 2) * (Real.sqrt 3)⁻¹) =
      (t ^ 2 + 3)⁻¹ := by
    have hsq_div : (t / Real.sqrt 3) ^ 2 = t ^ 2 / 3 := by rw [div_pow, hs3_sq]
    have h3pos : 1 + t ^ 2 / 3 = (t ^ 2 + 3) / 3 := by ring
    rw [hsq_div, h3pos]
    field_simp [hs3_ne, hden_pos.ne']
    nlinarith [hs3_sq]
  rw [h1]
  field_simp [hden_pos.ne']
  ring

lemma tendsto_fPsiAux_atTop : Tendsto fPsiAux atTop (𝓝 0) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
  have h1 : Tendsto (fun t : ℝ => -t / (t ^ 2 + 3)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht => ?_)
      tendsto_inv_atTop_zero
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht_pos,
      abs_of_pos (by positivity : 0 < t ^ 2 + 3), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) ht_pos]
    nlinarith
  have hdiv : Tendsto (fun t : ℝ => t / Real.sqrt 3) atTop atTop :=
    Tendsto.atTop_div_const hs3 tendsto_id
  have harc : Tendsto (fun t : ℝ => (Real.sqrt 3)⁻¹ * Real.arctan (t / Real.sqrt 3))
      atTop (𝓝 (Real.pi / (2 * Real.sqrt 3))) := by
    have h0 : Tendsto (fun t : ℝ => Real.arctan (t / Real.sqrt 3)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
    have hmul := tendsto_const_nhds (x := (Real.sqrt 3)⁻¹).mul h0
    have hlim_eq : (Real.sqrt 3)⁻¹ * (Real.pi / 2) = Real.pi / (2 * Real.sqrt 3) := by
      field_simp [hs3_ne]
    rwa [hlim_eq] at hmul
  have hcomb : Tendsto fPsiAux atTop
      (𝓝 ((1 / 4 : ℝ) * (0 - (Real.pi / (2 * Real.sqrt 3) - Real.pi / (2 * Real.sqrt 3))))) :=
    (h1.sub (tendsto_const_nhds.sub harc)).const_mul (1 / 4 : ℝ)
  simpa using hcomb

lemma fPsiAux_bounds {t : ℝ} (ht : 1 ≤ t) :
    -(1 / 2 : ℝ) ≤ fPsiAux t ∧ fPsiAux t ≤ 0 := by
  have hmono : Monotone fPsiAux :=
    monotone_of_deriv_nonneg (fun x => (hasDerivAt_fPsiAux x).differentiableAt)
      (fun x => by rw [(hasDerivAt_fPsiAux x).deriv]; positivity)
  have hle0 : fPsiAux t ≤ 0 :=
    ge_of_tendsto tendsto_fPsiAux_atTop
      (eventually_ge_atTop t |>.mono fun s hs => hmono hs)
  have hge1 : fPsiAux 1 ≤ fPsiAux t := hmono ht
  have hs3_ge : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have harc_nn : 0 ≤ (Real.sqrt 3)⁻¹ * Real.arctan (1 / Real.sqrt 3) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 3)) (Real.arctan_nonneg.mpr (by positivity))
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have h1 : Real.pi / (2 * Real.sqrt 3) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hf1 : -(1 / 2 : ℝ) ≤ fPsiAux 1 := by
    have hraw : fPsiAux 1 =
        (1 / 4 : ℝ) *
          (-(1 / 4 : ℝ) -
            (Real.pi / (2 * Real.sqrt 3) -
              (Real.sqrt 3)⁻¹ * Real.arctan (1 / Real.sqrt 3))) := by
      unfold fPsiAux; ring
    rw [hraw]
    linarith
  exact ⟨le_trans hf1 hge1, hle0⟩

lemma contDiff_fPsiAux : ContDiff ℝ (⊤ : ℕ∞) fPsiAux := by
  unfold fPsiAux
  have hden : ∀ t : ℝ, t ^ 2 + 3 ≠ 0 := fun t => by positivity
  refine contDiff_const.mul ?_
  refine ((contDiff_id.neg.div ((contDiff_id.pow 2).add contDiff_const) hden).sub ?_)
  exact contDiff_const.sub
    (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _)))

/-- Witness transverse shear profile `ψ(v) = F_psi(√(w(v) - 3))` on `v < 0` (`ψ(v) = 0` for
`0 ≤ v`). -/
def psiWit (v : ℝ) : ℝ :=
  if v < 0 then fPsiAux (Real.sqrt (wLogWit v - 3)) else 0

/-- Witness transverse conformal profile `a_log(v) = (128 * w(v)²)⁻¹` on `v < 0` (`0` for `0 ≤ v`),
with `α(v, ξ) = (1 - ξ₂²)² * a_log(v)`. -/
def aLogWit (v : ℝ) : ℝ :=
  if v < 0 then (128 * (wLogWit v) ^ 2)⁻¹ else 0

def alphaWit (v : ℝ) (ξ : Vec3) : ℝ :=
  (1 - (ξ 2) ^ 2) ^ 2 * aLogWit v

def omegaSqWit (v : ℝ) (ξ : Vec3) : ℝ :=
  Real.exp (alphaWit v ξ)

/-- Explicit first and second derivatives of `psiWit` and `aLogWit` on `(-δ₀, 0)`. -/
def psiWitDeriv1 (v : ℝ) : ℝ :=
  Real.sqrt (wLogWit v - 3) / (4 * (-v) * (wLogWit v) ^ 2)

def psiWitDeriv2 (v : ℝ) : ℝ :=
  (2 * (wLogWit v) ^ 2 - 9 * wLogWit v + 12) /
    (8 * (-v) ^ 2 * (wLogWit v) ^ 3 * Real.sqrt (wLogWit v - 3))

def aLogWitDeriv1 (v : ℝ) : ℝ :=
  -(64 * (-v) * (wLogWit v) ^ 3)⁻¹

def aLogWitDeriv2 (v : ℝ) : ℝ :=
  -(wLogWit v - 3) / (64 * (-v) ^ 2 * (wLogWit v) ^ 4)

lemma psiWit_of_neg {v : ℝ} (hv : v < 0) :
    psiWit v = fPsiAux (Real.sqrt (wLogWit v - 3)) := by
  simp [psiWit, hv]

lemma psiWit_zero : psiWit 0 = 0 := by
  simp [psiWit]

lemma aLogWit_of_neg {v : ℝ} (hv : v < 0) :
    aLogWit v = (128 * (wLogWit v) ^ 2)⁻¹ := by
  simp [aLogWit, hv]

lemma aLogWit_zero : aLogWit 0 = 0 := by
  simp [aLogWit]

lemma exp_le_two_of_le_three_fifths {r : ℝ} (hr : r ≤ 3 / 5) :
    Real.exp r ≤ 2 := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-r / 3) :=
    le_trans (by linarith) (Real.add_one_le_exp (-r / 3))
  have hpos : 0 < Real.exp (r / 3) := Real.exp_pos _
  have hprod : Real.exp (r / 3) * Real.exp (-r / 3) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp (r / 3) ≤ 5 / 4 := by nlinarith
  have h3 : Real.exp r = Real.exp (r / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h3]
  nlinarith [sq_nonneg (Real.exp (r / 3))]

lemma half_le_exp_of_neg_half_le {r : ℝ} (hr : -(1 / 2 : ℝ) ≤ r) :
    (1 / 2 : ℝ) ≤ Real.exp r := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    exp_le_two_of_le_three_fifths (by norm_num)
  have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp r := Real.exp_le_exp.mpr hr
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]

lemma psiWit_bounds {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v ≤ 0) :
    -(1 / 2 : ℝ) ≤ psiWit v ∧ psiWit v ≤ 0 := by
  rcases lt_or_eq_of_le hv_hi with hv | rfl
  · rw [psiWit_of_neg hv]
    have hw : 4 < wLogWit v := wLogWit_gt_four hv_lo hv
    have ht : 1 ≤ Real.sqrt (wLogWit v - 3) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact fPsiAux_bounds ht
  · rw [psiWit_zero]
    constructor <;> norm_num

lemma aLogWit_bounds {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v ≤ 0) :
    0 ≤ aLogWit v ∧ aLogWit v ≤ (2048 : ℝ)⁻¹ := by
  rcases lt_or_eq_of_le hv_hi with hv | rfl
  · rw [aLogWit_of_neg hv]
    have hw : 4 < wLogWit v := wLogWit_gt_four hv_lo hv
    refine ⟨by positivity, ?_⟩
    rw [inv_le_inv₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [aLogWit_zero]
    constructor <;> norm_num

lemma alphaWit_bounds {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v ≤ 0)
    {ξ : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1) :
    0 ≤ alphaWit v ξ ∧ alphaWit v ξ ≤ (2048 : ℝ)⁻¹ := by
  have hnorm : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1 := norm_iotaS2Wit_sq ⟨ξ, hξ⟩
  have hq0 : 0 ≤ 1 - (ξ 2) ^ 2 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  have hq1 : 1 - (ξ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ξ 2)]
  have hq_sq : (1 - (ξ 2) ^ 2) ^ 2 ≤ 1 := by nlinarith
  obtain ⟨ha0, ha1⟩ := aLogWit_bounds hv_lo hv_hi
  unfold alphaWit
  exact ⟨mul_nonneg (sq_nonneg _) ha0,
    le_trans (mul_le_of_le_one_left ha0 hq_sq) ha1⟩

lemma omegaSqWit_bounds {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v ≤ 0)
    {ξ : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1) :
    1 ≤ omegaSqWit v ξ ∧ omegaSqWit v ξ ≤ 2 := by
  obtain ⟨h0, h1⟩ := alphaWit_bounds hv_lo hv_hi hξ
  unfold omegaSqWit
  exact ⟨Real.one_le_exp h0, exp_le_two_of_le_three_fifths (le_trans h1 (by norm_num))⟩

lemma hasDerivAt_wLogWit {v : ℝ} (hv : v < 0) :
    HasDerivAt wLogWit ((-v)⁻¹) v := by
  have hnv : 0 < -v := neg_pos.mpr hv
  have hd := ((hasDerivAt_neg v).log hnv.ne').const_sub (1 : ℝ)
  refine hd.congr_deriv ?_
  field_simp [hv.ne]

lemma contDiffOn_wLogWit : ContDiffOn ℝ (⊤ : ℕ∞) wLogWit (Set.Ioo (-δ0Wit) 0) := by
  intro v hv
  have hnv : -v ≠ 0 := (neg_pos.mpr hv.2).ne'
  exact (contDiffAt_const.sub (contDiffAt_id.neg.log hnv)).contDiffWithinAt

lemma contDiffOn_psiWit : ContDiffOn ℝ (⊤ : ℕ∞) psiWit (Set.Ioo (-δ0Wit) 0) := by
  refine (contDiff_fPsiAux.comp_contDiffOn ?_).congr fun v hv => psiWit_of_neg hv.2
  intro v hv
  have hw : wLogWit v - 3 ≠ 0 := by linarith [wLogWit_gt_four hv.1 hv.2]
  exact (((contDiffOn_wLogWit.contDiffAt (isOpen_Ioo.mem_nhds hv)).sub
    contDiffAt_const).sqrt hw).contDiffWithinAt

lemma contDiffOn_aLogWit : ContDiffOn ℝ (⊤ : ℕ∞) aLogWit (Set.Ioo (-δ0Wit) 0) := by
  refine (ContDiffOn.inv ?_ ?_).congr fun v hv => aLogWit_of_neg hv.2
  · exact contDiffOn_const.mul (contDiffOn_wLogWit.pow 2)
  · intro v hv
    have hw : 4 < wLogWit v := wLogWit_gt_four hv.1 hv.2
    positivity

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b =>
    ⟨max b 0 ^ 2, fun x hx =>
      le_trans (le_max_left b 0)
        (by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx)⟩

lemma continuousOn_psiWit : ContinuousOn psiWit (Set.Ioc (-δ0Wit) 0) := by
  intro v hv
  rcases lt_or_eq_of_le hv.2 with hlt | rfl
  · exact (contDiffOn_psiWit.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨hv.1, hlt⟩)).continuousWithinAt
  · rw [ContinuousWithinAt, psiWit_zero]
    have hlim : Tendsto psiWit (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      have hneg : Tendsto (fun x : ℝ => -x) (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact neg_pos.mpr hx
      have hlog : Tendsto (fun x : ℝ => -Real.log (-x)) (𝓝[<] (0 : ℝ)) atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hneg)
      have hw3 : Tendsto (fun x : ℝ => wLogWit x - 3) (𝓝[<] (0 : ℝ)) atTop := by
        have h1 : (fun x : ℝ => wLogWit x - 3) = (fun x : ℝ => -Real.log (-x) + (-2 : ℝ)) := by
          funext x; unfold wLogWit; ring
        rw [h1]
        exact hlog.atTop_add tendsto_const_nhds
      have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (wLogWit x - 3)) (𝓝[<] (0 : ℝ)) atTop :=
        tendsto_sqrt_atTop.comp hw3
      exact (tendsto_fPsiAux_atTop.comp hsqrt).congr'
        (eventually_mem_nhdsWithin.mono fun x hx => (psiWit_of_neg hx).symm)
    have hsub : Set.Ioc (-δ0Wit) 0 ⊆ Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} := fun x hx =>
      hx.2.lt_or_eq.imp id fun h => by simp [h]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono (0 : ℝ) hsub)
    rw [nhdsWithin_union, tendsto_sup]
    refine ⟨hlim, ?_⟩
    rw [nhdsWithin_singleton]
    simpa [psiWit_zero] using tendsto_pure_nhds psiWit 0

lemma continuousOn_aLogWit : ContinuousOn aLogWit (Set.Ioc (-δ0Wit) 0) := by
  intro v hv
  rcases lt_or_eq_of_le hv.2 with hlt | rfl
  · exact (contDiffOn_aLogWit.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨hv.1, hlt⟩)).continuousWithinAt
  · rw [ContinuousWithinAt, aLogWit_zero]
    have hlim : Tendsto aLogWit (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      have hneg : Tendsto (fun x : ℝ => -x) (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact neg_pos.mpr hx
      have hlog : Tendsto (fun x : ℝ => -Real.log (-x)) (𝓝[<] (0 : ℝ)) atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hneg)
      have hw : Tendsto wLogWit (𝓝[<] (0 : ℝ)) atTop := by
        have h1 : wLogWit = (fun x : ℝ => -Real.log (-x) + (1 : ℝ)) := by
          funext x; unfold wLogWit; ring
        rw [h1]
        exact hlog.atTop_add tendsto_const_nhds
      have hden : Tendsto (fun x : ℝ => 128 * (wLogWit x) ^ 2) (𝓝[<] (0 : ℝ)) atTop :=
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 128)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hw)
      exact (tendsto_inv_atTop_zero.comp hden).congr'
        (eventually_mem_nhdsWithin.mono fun x hx => (aLogWit_of_neg hx).symm)
    have hsub : Set.Ioc (-δ0Wit) 0 ⊆ Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} := fun x hx =>
      hx.2.lt_or_eq.imp id fun h => by simp [h]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono (0 : ℝ) hsub)
    rw [nhdsWithin_union, tendsto_sup]
    refine ⟨hlim, ?_⟩
    rw [nhdsWithin_singleton]
    simpa [aLogWit_zero] using tendsto_pure_nhds aLogWit 0

lemma hasDerivAt_psiWit {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    HasDerivAt psiWit (psiWitDeriv1 v) v := by
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hw3_pos : 0 < wLogWit v - 3 := by linarith
  have ht_pos : 0 < Real.sqrt (wLogWit v - 3) := Real.sqrt_pos.mpr hw3_pos
  have hsq : Real.sqrt (wLogWit v - 3) ^ 2 = wLogWit v - 3 := Real.sq_sqrt hw3_pos.le
  have hd_t : HasDerivAt (fun x => Real.sqrt (wLogWit x - 3))
      ((-v)⁻¹ / (2 * Real.sqrt (wLogWit v - 3))) v :=
    ((hasDerivAt_wLogWit hv_hi).sub_const 3).sqrt hw3_pos.ne'
  have hd_comp := (hasDerivAt_fPsiAux (Real.sqrt (wLogWit v - 3))).comp v hd_t
  have hev : psiWit =ᶠ[𝓝 v] fun x => fPsiAux (Real.sqrt (wLogWit x - 3)) := by
    filter_upwards [isOpen_Iio.mem_nhds hv_hi] with x hx
    exact psiWit_of_neg hx
  refine (hd_comp.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold psiWitDeriv1
  have h1 : Real.sqrt (wLogWit v - 3) ^ 2 + 3 = wLogWit v := by linarith [hsq]
  rw [h1]
  field_simp [hv_hi.ne, ht_pos.ne', (by linarith : wLogWit v ≠ 0)]
  norm_num

lemma hasDerivAt_psiWitDeriv1 {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    HasDerivAt psiWitDeriv1 (psiWitDeriv2 v) v := by
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hw3_pos : 0 < wLogWit v - 3 := by linarith
  have ht_pos : 0 < Real.sqrt (wLogWit v - 3) := Real.sqrt_pos.mpr hw3_pos
  have hsq : Real.sqrt (wLogWit v - 3) ^ 2 = wLogWit v - 3 := Real.sq_sqrt hw3_pos.le
  have hd_num : HasDerivAt (fun x => Real.sqrt (wLogWit x - 3))
      ((-v)⁻¹ / (2 * Real.sqrt (wLogWit v - 3))) v :=
    ((hasDerivAt_wLogWit hv_hi).sub_const 3).sqrt hw3_pos.ne'
  have hd_den : HasDerivAt (fun x => 4 * (-x) * (wLogWit x) ^ 2)
      (4 * (-1 : ℝ) * (wLogWit v) ^ 2 + 4 * (-v) * (2 * wLogWit v * (-v)⁻¹)) v := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * (-x)) (4 * (-1 : ℝ)) v :=
      (hasDerivAt_neg v).const_mul 4
    have h2 : HasDerivAt (fun x : ℝ => (wLogWit x) ^ 2) (2 * wLogWit v * (-v)⁻¹) v := by
      have hp := (hasDerivAt_wLogWit hv_hi).pow 2
      exact hp.congr_deriv (by ring)
    exact h1.mul h2
  have hden_ne : 4 * (-v) * (wLogWit v) ^ 2 ≠ 0 := by
    have : 0 < -v := neg_pos.mpr hv_hi; positivity
  refine (hd_num.div hd_den hden_ne).congr_deriv ?_
  unfold psiWitDeriv2
  field_simp [hv_hi.ne, ht_pos.ne', (by linarith : wLogWit v ≠ 0)]
  rw [hsq]; ring

lemma hasDerivAt_aLogWit {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    HasDerivAt aLogWit (aLogWitDeriv1 v) v := by
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hd_den : HasDerivAt (fun x => 128 * (wLogWit x) ^ 2)
      (128 * (2 * wLogWit v * (-v)⁻¹)) v := by
    have h2 : HasDerivAt (fun x : ℝ => (wLogWit x) ^ 2) (2 * wLogWit v * (-v)⁻¹) v := by
      have hp := (hasDerivAt_wLogWit hv_hi).pow 2
      exact hp.congr_deriv (by ring)
    exact h2.const_mul 128
  have hden_ne : 128 * (wLogWit v) ^ 2 ≠ 0 := by positivity
  have hev : aLogWit =ᶠ[𝓝 v] fun x => (128 * (wLogWit x) ^ 2)⁻¹ := by
    filter_upwards [isOpen_Iio.mem_nhds hv_hi] with x hx
    exact aLogWit_of_neg hx
  refine ((hd_den.inv hden_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  unfold aLogWitDeriv1
  field_simp [hv_hi.ne, (by linarith : wLogWit v ≠ 0)]
  ring

lemma hasDerivAt_aLogWitDeriv1 {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    HasDerivAt aLogWitDeriv1 (aLogWitDeriv2 v) v := by
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hd_den : HasDerivAt (fun x => 64 * (-x) * (wLogWit x) ^ 3)
      (64 * (-1 : ℝ) * (wLogWit v) ^ 3 +
        64 * (-v) * (3 * (wLogWit v) ^ 2 * (-v)⁻¹)) v := by
    have h1 : HasDerivAt (fun x : ℝ => 64 * (-x)) (64 * (-1 : ℝ)) v :=
      (hasDerivAt_neg v).const_mul 64
    have h2 : HasDerivAt (fun x : ℝ => (wLogWit x) ^ 3)
        (3 * (wLogWit v) ^ 2 * (-v)⁻¹) v := by
      have hp := (hasDerivAt_wLogWit hv_hi).pow 3
      exact hp.congr_deriv (by ring)
    exact h1.mul h2
  have hden_ne : 64 * (-v) * (wLogWit v) ^ 3 ≠ 0 := by
    have : 0 < -v := neg_pos.mpr hv_hi; positivity
  refine ((hd_den.inv hden_ne).neg).congr_deriv ?_
  unfold aLogWitDeriv2
  field_simp [hv_hi.ne, (by linarith : wLogWit v ≠ 0)]
  ring

/-- Exact Raychaudhuri identity cancelling `R₁₁ + R₂₂ = 0` identically on `(-δ₀, 0) × S²`. -/
lemma raychaudhuri_balance_aLog_psi {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    2 * aLogWitDeriv2 v + (1 / 2 : ℝ) * (psiWitDeriv1 v) ^ 2 = 0 := by
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hw3_pos : 0 < wLogWit v - 3 := by linarith
  have hsq : Real.sqrt (wLogWit v - 3) ^ 2 = wLogWit v - 3 := Real.sq_sqrt hw3_pos.le
  unfold aLogWitDeriv2 psiWitDeriv1
  rw [div_pow, hsq]
  field_simp [hv_hi.ne, (by linarith : wLogWit v ≠ 0)]
  ring

/-- Monotone `L¹(0, δ₀)` radial derivative envelope `E_wit(t) = (t (1 - log t)^{3/2})⁻¹`. -/
def envWit (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo 0 δ0Wit then
    (t * (1 - Real.log t) * Real.sqrt (1 - Real.log t))⁻¹
  else 0

lemma envWit_of_mem {t : ℝ} (ht : t ∈ Set.Ioo 0 δ0Wit) :
    envWit t = (t * (1 - Real.log t) * Real.sqrt (1 - Real.log t))⁻¹ := by
  simp [envWit, ht]

lemma measurable_envWit : Measurable envWit := by
  unfold envWit
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  exact ((measurable_id.mul (measurable_const.sub Real.measurable_log)).mul
    (measurable_const.sub Real.measurable_log).sqrt).inv

lemma envWit_nonneg {t : ℝ} (ht : t ∈ Set.Ioo 0 δ0Wit) : 0 ≤ envWit t := by
  rw [envWit_of_mem ht]
  have hw : 4 < 1 - Real.log t := by
    have h := wLogWit_gt_four (v := -t) (by linarith [ht.2]) (by linarith [ht.1])
    simpa [wLogWit] using h
  have ht_pos : 0 < t := ht.1
  positivity

lemma envWit_nonneg_all (t : ℝ) : 0 ≤ envWit t := by
  by_cases ht : t ∈ Set.Ioo 0 δ0Wit
  · exact envWit_nonneg ht
  · simp [envWit, ht]

lemma antitoneOn_envWit : AntitoneOn envWit (Set.Ioo 0 δ0Wit) := by
  let g : ℝ → ℝ := fun t => t * (1 - Real.log t) * Real.sqrt (1 - Real.log t)
  have hg_pos : ∀ t ∈ Set.Ioo 0 δ0Wit, 0 < g t := by
    intro t ht
    have hw : 4 < 1 - Real.log t := by
      have h := wLogWit_gt_four (v := -t) (by linarith [ht.2]) (by linarith [ht.1])
      simpa [wLogWit] using h
    have ht_pos : 0 < t := ht.1
    dsimp [g]; positivity
  have hg_deriv : ∀ t ∈ Set.Ioo 0 δ0Wit,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t := by
    intro t ht
    have hw : 4 < 1 - Real.log t := by
      have h := wLogWit_gt_four (v := -t) (by linarith [ht.2]) (by linarith [ht.1])
      simpa [wLogWit] using h
    have ht_pos : 0 < t := ht.1
    have hw_pos : 0 < 1 - Real.log t := by linarith
    have hsq : Real.sqrt (1 - Real.log t) ^ 2 = 1 - Real.log t := Real.sq_sqrt hw_pos.le
    have hdu : HasDerivAt (fun s => 1 - Real.log s) (-t⁻¹) t := by
      simpa using (Real.hasDerivAt_log ht_pos.ne').const_sub 1
    have h1 : HasDerivAt (fun s => s * (1 - Real.log s))
        (1 * (1 - Real.log t) + t * (-t⁻¹)) t :=
      (hasDerivAt_id t).mul hdu
    have h2 : HasDerivAt (fun s => Real.sqrt (1 - Real.log s))
        ((-t⁻¹) / (2 * Real.sqrt (1 - Real.log t))) t :=
      hdu.sqrt hw_pos.ne'
    refine ⟨Real.sqrt (1 - Real.log t) * ((1 - Real.log t) - 3 / 2), ?_, ?_⟩
    · exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    · refine (h1.mul h2).congr_deriv ?_
      have hsqrt_ne : Real.sqrt (1 - Real.log t) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      field_simp [ht_pos.ne', hsqrt_ne]
      nlinarith [hsq]
  have hg_mono : MonotoneOn g (Set.Ioo 0 δ0Wit) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ0Wit) ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, _, hd⟩ := hg_deriv t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨_, _, hd⟩ := hg_deriv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨d, hd_nn, hd⟩ := hg_deriv t ht
      rwa [hd.deriv]
  intro a ha b hb hab
  rw [envWit_of_mem ha, envWit_of_mem hb]
  exact inv_anti₀ (hg_pos a ha) (hg_mono ha hb hab)

lemma abs_psiWitDeriv1_le_envWit {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    |psiWitDeriv1 v| ≤ envWit (-v) := by
  have ht : -v ∈ Set.Ioo 0 δ0Wit := ⟨neg_pos.mpr hv_hi, by linarith⟩
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hnv_pos : 0 < -v := ht.1
  rw [envWit_of_mem ht]
  have hw_eq : 1 - Real.log (-v) = wLogWit v := rfl
  rw [hw_eq]
  unfold psiWitDeriv1
  rw [abs_of_nonneg (by positivity), inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hsqrt_le : Real.sqrt (wLogWit v - 3) ≤ Real.sqrt (wLogWit v) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt (wLogWit v) * Real.sqrt (wLogWit v) = wLogWit v :=
    Real.mul_self_sqrt (by linarith)
  have h1 : Real.sqrt (wLogWit v - 3) * Real.sqrt (wLogWit v) ≤ wLogWit v :=
    calc Real.sqrt (wLogWit v - 3) * Real.sqrt (wLogWit v)
        ≤ Real.sqrt (wLogWit v) * Real.sqrt (wLogWit v) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = wLogWit v := hsq
  have h2 : (-v * wLogWit v) * (Real.sqrt (wLogWit v - 3) * Real.sqrt (wLogWit v)) ≤
      (-v * wLogWit v) * wLogWit v :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 0 ≤ (-v) * (wLogWit v) ^ 2 := by positivity
  linarith

lemma abs_aLogWitDeriv1_le_envWit {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v < 0) :
    |aLogWitDeriv1 v| ≤ envWit (-v) := by
  have ht : -v ∈ Set.Ioo 0 δ0Wit := ⟨neg_pos.mpr hv_hi, by linarith⟩
  have hw4 : 4 < wLogWit v := wLogWit_gt_four hv_lo hv_hi
  have hnv_pos : 0 < -v := ht.1
  rw [envWit_of_mem ht]
  have hw_eq : 1 - Real.log (-v) = wLogWit v := rfl
  rw [hw_eq]
  unfold aLogWitDeriv1
  rw [abs_neg, abs_of_nonneg (by positivity)]
  apply inv_anti₀ (by positivity)
  have hsqrt_le : Real.sqrt (wLogWit v) ≤ wLogWit v := by
    have hsq : Real.sqrt (wLogWit v) * Real.sqrt (wLogWit v) = wLogWit v :=
      Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (wLogWit v)]
  have h1 : (-v * wLogWit v) * Real.sqrt (wLogWit v) ≤ (-v * wLogWit v) * wLogWit v :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have h2 : (wLogWit v) ^ 2 ≤ (wLogWit v) ^ 3 := by nlinarith
  have h3 : (-v) * (wLogWit v) ^ 2 ≤ (-v) * (wLogWit v) ^ 3 :=
    mul_le_mul_of_nonneg_left h2 hnv_pos.le
  have h4 : 0 ≤ (-v) * (wLogWit v) ^ 3 := by positivity
  linarith

private def antiderivEnvWit (t : ℝ) : ℝ :=
  2 * (Real.sqrt (1 - Real.log t))⁻¹

private lemma hasDerivAt_antiderivEnvWit {t : ℝ} (ht : t ∈ Set.Ioo 0 δ0Wit) :
    HasDerivAt antiderivEnvWit (envWit t) t := by
  rw [envWit_of_mem ht]
  have hw : 4 < 1 - Real.log t := by
    have h := wLogWit_gt_four (v := -t) (by linarith [ht.2]) (by linarith [ht.1])
    simpa [wLogWit] using h
  have ht_pos : 0 < t := ht.1
  have hw_pos : 0 < 1 - Real.log t := by linarith
  have hsq : Real.sqrt (1 - Real.log t) ^ 2 = 1 - Real.log t := Real.sq_sqrt hw_pos.le
  have hsqrt_ne : Real.sqrt (1 - Real.log t) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  have hdu : HasDerivAt (fun s => 1 - Real.log s) (-t⁻¹) t := by
    simpa using (Real.hasDerivAt_log ht_pos.ne').const_sub 1
  have hd := ((hdu.sqrt hw_pos.ne').inv hsqrt_ne).const_mul 2
  refine hd.congr_deriv ?_
  field_simp [ht_pos.ne', hsqrt_ne, hw_pos.ne']
  nlinarith [hsq]

private lemma antiderivEnvWit_bounds {t : ℝ} (ht : t ∈ Set.Ioo 0 δ0Wit) :
    0 ≤ antiderivEnvWit t ∧ antiderivEnvWit t ≤ 1 := by
  have hw : 4 < 1 - Real.log t := by
    have h := wLogWit_gt_four (v := -t) (by linarith [ht.2]) (by linarith [ht.1])
    simpa [wLogWit] using h
  have hsqrt_gt2 : 2 < Real.sqrt (1 - Real.log t) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  unfold antiderivEnvWit
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

lemma continuousOn_envWit : ContinuousOn envWit (Set.Ioo 0 δ0Wit) := by
  intro t ht
  have hw : 4 < 1 - Real.log t := by
    have h := wLogWit_gt_four (v := -t) (by linarith [ht.2]) (by linarith [ht.1])
    simpa [wLogWit] using h
  have ht_pos : 0 < t := ht.1
  have hden_ne : t * (1 - Real.log t) * Real.sqrt (1 - Real.log t) ≠ 0 := by positivity
  have hca : ContinuousAt (fun s => (s * (1 - Real.log s) * Real.sqrt (1 - Real.log s))⁻¹) t :=
    ((continuousAt_id.mul (continuousAt_const.sub (Real.continuousAt_log ht_pos.ne'))).mul
      (continuousAt_const.sub (Real.continuousAt_log ht_pos.ne')).sqrt).inv₀ hden_ne
  have hev : envWit =ᶠ[𝓝 t]
      fun s => (s * (1 - Real.log s) * Real.sqrt (1 - Real.log s))⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact envWit_of_mem hs
  exact (hca.congr hev.symm).continuousWithinAt

private lemma lintegral_envWit_Icc_le_one {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Ioo 0 δ0Wit) :
    ∫⁻ t in Set.Icc a b, ENNReal.ofReal (envWit t) ≤ ENNReal.ofReal 1 := by
  have hint : IntegrableOn envWit (Set.Icc a b) :=
    (continuousOn_envWit.mono hsub).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => envWit_nonneg (hsub hs))]
  apply ENNReal.ofReal_le_ofReal
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_antiderivEnvWit (hsub (by rwa [Set.uIcc_of_le hab] at hs)))
    ((continuousOn_envWit.mono (by rwa [Set.uIcc_of_le hab])).intervalIntegrable)
  rw [hftc]
  linarith [(antiderivEnvWit_bounds (hsub ⟨le_rfl, hab⟩)).1,
    (antiderivEnvWit_bounds (hsub ⟨hab, le_rfl⟩)).2]

lemma memLp_envWit_one :
    MemLp envWit (ENNReal.ofReal 1) (volume.restrict (Set.Ioo 0 δ0Wit)) := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  refine ⟨measurable_envWit.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henn_eq : ∀ s : ℝ, (‖envWit s‖₊ : ℝ≥0∞) = ENNReal.ofReal (envWit s) := fun s => by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg (envWit_nonneg_all s)]
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n t =>
    (Set.Icc (δ0Wit / (n + 3 : ℝ)) (δ0Wit * (1 - (n + 3 : ℝ)⁻¹))).indicator
      (fun s => ENNReal.ofReal (envWit s)) t
  have hseq_mono : Monotone seq := by
    intro m n hmn t
    dsimp [seq]
    apply Set.indicator_le_indicator_of_subset
    · intro s hs
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hm3 : (0 : ℝ) < m + 3 := by positivity
      have hinv : (n + 3 : ℝ)⁻¹ ≤ (m + 3 : ℝ)⁻¹ := inv_anti₀ hm3 (by linarith)
      have hδ := δ0Wit_pos
      refine ⟨le_trans ?_ hs.1, le_trans hs.2 ?_⟩
      · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hδ.le
      · nlinarith
    · exact fun _ => zero_le
  have hseq_meas : ∀ n, Measurable (seq n) := fun n =>
    (ENNReal.measurable_ofReal.comp measurable_envWit).indicator measurableSet_Icc
  have hseq_sup : ∀ t ∈ Set.Ioo 0 δ0Wit, (⨆ n, seq n t) = (‖envWit t‖₊ : ℝ≥0∞) := by
    intro t ht
    rw [henn_eq t]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      dsimp [seq]
      by_cases h : t ∈ Set.Icc (δ0Wit / (n + 3 : ℝ)) (δ0Wit * (1 - (n + 3 : ℝ)⁻¹))
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (δ0Wit / t)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (δ0Wit / (δ0Wit - t))
      let N := max N₁ N₂
      refine le_iSup_of_le N ?_
      have hmem : t ∈ Set.Icc (δ0Wit / (N + 3 : ℝ)) (δ0Wit * (1 - (N + 3 : ℝ)⁻¹)) := by
        have ht_pos : 0 < t := ht.1
        have hsub_pos : 0 < δ0Wit - t := sub_pos.mpr ht.2
        have hN_ge1 : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        have hN_ge2 : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        have hN3_pos : (0 : ℝ) < N + 3 := by positivity
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ hN3_pos]
          have h1 : δ0Wit < (N₁ : ℝ) * t := (div_lt_iff₀ ht_pos).mp hN₁
          nlinarith
        · have h2 : δ0Wit < (N₂ : ℝ) * (δ0Wit - t) := (div_lt_iff₀ hsub_pos).mp hN₂
          have h3 : δ0Wit * (N + 3 : ℝ)⁻¹ ≤ δ0Wit - t := by
            rw [← div_eq_mul_inv, div_le_iff₀ hN3_pos]
            nlinarith
          linarith
      dsimp [seq]
      rw [Set.indicator_of_mem hmem]
  have hconv : (∫⁻ t in Set.Ioo 0 δ0Wit, (‖envWit t‖₊ : ℝ≥0∞)) =
      ⨆ n, ∫⁻ t in Set.Ioo 0 δ0Wit, seq n t := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => (hseq_sup t ht).symm,
      lintegral_iSup hseq_meas hseq_mono]
  change (∫⁻ t in Set.Ioo 0 δ0Wit, (‖envWit t‖₊ : ℝ≥0∞)) < ⊤
  rw [hconv]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top : ENNReal.ofReal 1 < ⊤)
  let a := δ0Wit / (n + 3 : ℝ)
  let b := δ0Wit * (1 - (n + 3 : ℝ)⁻¹)
  have hδ := δ0Wit_pos
  have hn3 : (0 : ℝ) < n + 3 := by positivity
  have ha_pos : 0 < a := div_pos hδ hn3
  have hab : a ≤ b := by
    dsimp [a, b]
    have hinv : (n + 3 : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith : (3 : ℝ) ≤ n + 3)
    have hdiv : δ0Wit / (n + 3 : ℝ) = δ0Wit * (n + 3 : ℝ)⁻¹ := div_eq_mul_inv _ _
    nlinarith
  have hb_lt : b < δ0Wit := by
    dsimp [b]
    have hinv_pos : 0 < (n + 3 : ℝ)⁻¹ := inv_pos.mpr hn3
    nlinarith
  have hsub_Ioo : Set.Icc a b ⊆ Set.Ioo 0 δ0Wit := fun s hs =>
    ⟨lt_of_lt_of_le ha_pos hs.1, lt_of_le_of_lt hs.2 hb_lt⟩
  dsimp [seq]
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hsub_Ioo]
  exact lintegral_envWit_Icc_le_one hab hsub_Ioo

/-! ### 3. Global Pole-Free Ambient Screen Bilinear Form `bScreenWit` -/

/-- Standard Euclidean inner product on `Vec3` typed syntactically as `Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ`. -/
def innerBilin3 : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3,
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)

lemma innerBilin3_apply (V₁ V₂ : Vec3) : innerBilin3 V₁ V₂ = ⟪V₁, V₂⟫ := by
  rw [PiLp.inner_apply]
  simp only [innerBilin3, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Azimuthal cross-product functional `W_ξ(V) = -ξ₁ V₀ + ξ₀ V₁` on `Vec3`. -/
def wCrossFunctional (ξ : Vec3) : Vec3 →L[ℝ] ℝ :=
  -(ξ 1) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) +
    (ξ 0) • (EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ)

lemma wCrossFunctional_apply (ξ V : Vec3) :
    wCrossFunctional ξ V = -(ξ 1) * (V 0) + (ξ 0) * (V 1) := by
  simp [wCrossFunctional]

/-- Axis-aligned trace-free ambient symmetric bilinear form
`σ_ξ(V₁, V₂) = V₁₂ V₂₂ - W_ξ(V₁) W_ξ(V₂)` on `Vec3`, smoothly vanishing at the poles `ξ₂ = ±1`
when restricted to `ξ⊥`. -/
def sigmaBilinS2 (ξ : Vec3) : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) -
    (wCrossFunctional ξ).smulRight (wCrossFunctional ξ)

lemma sigmaBilinS2_apply (ξ V₁ V₂ : Vec3) :
    sigmaBilinS2 ξ V₁ V₂ =
      (V₁ 2) * (V₂ 2) - wCrossFunctional ξ V₁ * wCrossFunctional ξ V₂ := by
  simp [sigmaBilinS2]

lemma sigmaBilinS2_symm (ξ V₁ V₂ : Vec3) :
    sigmaBilinS2 ξ V₁ V₂ = sigmaBilinS2 ξ V₂ V₁ := by
  simp only [sigmaBilinS2_apply]
  ring

/-- Polynomial sum-of-squares identity on `ξ⊥ ⊂ ℝ³` (`ξ ∈ S²`):
`V₁₂ V₂₂ + W_ξ(V₁) W_ξ(V₂) = (1 - ξ₂²) ⟪V₁, V₂⟫`. -/
lemma sphere_tangent_quad_sum {ξ V₁ V₂ : Vec3}
    (hξ : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1)
    (h1 : ⟪ξ, V₁⟫ = 0) (h2 : ⟪ξ, V₂⟫ = 0) :
    (V₁ 2) * (V₂ 2) + wCrossFunctional ξ V₁ * wCrossFunctional ξ V₂ =
      (1 - (ξ 2) ^ 2) * ⟪V₁, V₂⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 ⊢
  simp only [wCrossFunctional_apply, RCLike.inner_apply, conj_trivial] at h1 h2 ⊢
  have h1z : 1 - ξ.ofLp 2 ^ 2 = ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 := by linarith [hξ]
  have hv1 : ξ.ofLp 0 * V₁.ofLp 0 + ξ.ofLp 1 * V₁.ofLp 1 = -(ξ.ofLp 2 * V₁.ofLp 2) := by
    linarith [h1]
  have hv2 : ξ.ofLp 0 * V₂.ofLp 0 + ξ.ofLp 1 * V₂.ofLp 1 = -(ξ.ofLp 2 * V₂.ofLp 2) := by
    linarith [h2]
  have hlag : (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) * (V₁.ofLp 0 * V₂.ofLp 0 + V₁.ofLp 1 * V₂.ofLp 1) =
      (ξ.ofLp 0 * V₁.ofLp 0 + ξ.ofLp 1 * V₁.ofLp 1) *
        (ξ.ofLp 0 * V₂.ofLp 0 + ξ.ofLp 1 * V₂.ofLp 1) +
      (-ξ.ofLp 1 * V₁.ofLp 0 + ξ.ofLp 0 * V₁.ofLp 1) *
        (-ξ.ofLp 1 * V₂.ofLp 0 + ξ.ofLp 0 * V₂.ofLp 1) := by ring
  rw [hv1, hv2] at hlag
  have hrhs : (1 - ξ.ofLp 2 ^ 2) *
      (V₂.ofLp 0 * V₁.ofLp 0 + V₂.ofLp 1 * V₁.ofLp 1 + V₂.ofLp 2 * V₁.ofLp 2) =
      (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) * (V₁.ofLp 0 * V₂.ofLp 0 + V₁.ofLp 1 * V₂.ofLp 1) +
      (1 - ξ.ofLp 2 ^ 2) * (V₁.ofLp 2 * V₂.ofLp 2) := by
    conv_lhs => rw [show V₂.ofLp 0 * V₁.ofLp 0 + V₂.ofLp 1 * V₁.ofLp 1 + V₂.ofLp 2 * V₁.ofLp 2 =
      (V₁.ofLp 0 * V₂.ofLp 0 + V₁.ofLp 1 * V₂.ofLp 1) + V₁.ofLp 2 * V₂.ofLp 2 by ring]
    rw [mul_add]
    congr 1
    rw [h1z]
  rw [hrhs, hlag]
  ring

/-- Global pole-free ambient screen bilinear form on `Vec3`, pulling back to the `C^∞` screen
metric `γ_screen u v ϑ` on `S2Wit` for `v ∈ (-δ₀, 0)` and to `hS2Wit` at `v = 0`. -/
def bScreenWit (v : ℝ) (ξ : Vec3) : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  Real.exp (2 * alphaWit v ξ) •
    (Real.cosh ((1 - (ξ 2) ^ 2) * psiWit v) • innerBilin3 +
      (psiWit v * sinhcReal ((1 - (ξ 2) ^ 2) * psiWit v)) • sigmaBilinS2 ξ)

lemma bScreenWit_apply (v : ℝ) (ξ V₁ V₂ : Vec3) :
    bScreenWit v ξ V₁ V₂ =
      Real.exp (2 * alphaWit v ξ) *
        (Real.cosh ((1 - (ξ 2) ^ 2) * psiWit v) * ⟪V₁, V₂⟫ +
          psiWit v * sinhcReal ((1 - (ξ 2) ^ 2) * psiWit v) * sigmaBilinS2 ξ V₁ V₂) := by
  simp [bScreenWit, innerBilin3_apply]; ring

lemma bScreenWit_symm (v : ℝ) (ξ V₁ V₂ : Vec3) :
    bScreenWit v ξ V₁ V₂ = bScreenWit v ξ V₂ V₁ := by
  simp only [bScreenWit_apply, real_inner_comm V₁ V₂, sigmaBilinS2_symm ξ V₁ V₂]

lemma bScreenWit_zero (ξ V₁ V₂ : Vec3) :
    bScreenWit 0 ξ V₁ V₂ = ⟪V₁, V₂⟫ := by
  simp [bScreenWit_apply, alphaWit, aLogWit_zero, psiWit_zero]

/-- Uniform coercivity and upper bound `(1/2) ‖V‖² ≤ bScreenWit v ξ V V ≤ 2 ‖V‖²` for all
`v ∈ (-δ₀, 0]`, `ξ ∈ S²`, and `V ∈ ξ⊥`. -/
lemma bScreenWit_quad_bounds {v : ℝ} (hv_lo : -δ0Wit < v) (hv_hi : v ≤ 0)
    {ξ V : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1) (hperp : ⟪ξ, V⟫ = 0) :
    (1 / 2 : ℝ) * ‖V‖ ^ 2 ≤ bScreenWit v ξ V V ∧
      bScreenWit v ξ V V ≤ 2 * ‖V‖ ^ 2 := by
  have hξ_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1 := norm_iotaS2Wit_sq ⟨ξ, hξ⟩
  have hsum := sphere_tangent_quad_sum hξ_sq hperp hperp
  let q : ℝ := 1 - EuclideanSpace.proj 2 ξ ^ 2
  have hq_eq : 1 - (ξ 2) ^ 2 = q := rfl
  have hq0 : 0 ≤ q := by
    change 0 ≤ 1 - (ξ 2) ^ 2
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), hξ_sq]
  have hq1 : q ≤ 1 := by
    change 1 - (ξ 2) ^ 2 ≤ 1
    nlinarith [sq_nonneg (ξ 2)]
  obtain ⟨hα0, hα1⟩ := alphaWit_bounds hv_lo hv_hi hξ
  obtain ⟨hψ0, hψ1⟩ := psiWit_bounds hv_lo hv_hi
  have hV_norm : ⟪V, V⟫ = ‖V‖ ^ 2 := real_inner_self_eq_norm_sq V
  let A : ℝ := (EuclideanSpace.proj 2 V) ^ 2
  let B : ℝ := (wCrossFunctional ξ V) ^ 2
  have hA_nn : 0 ≤ A := sq_nonneg _
  have hB_nn : 0 ≤ B := sq_nonneg _
  have hAB_sum : A + B = q * ‖V‖ ^ 2 := by
    rw [← hV_norm]
    simpa [A, B, q, sq] using hsum
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hAB0 : A + B = 0 := by rw [hAB_sum, ← hq_zero, zero_mul]
    have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    have hα_zero : alphaWit v ξ = 0 := by
      unfold alphaWit; rw [hq_eq, ← hq_zero]; ring
    have hsig0 : sigmaBilinS2 ξ V V = 0 := by
      rw [sigmaBilinS2_apply]
      change (EuclideanSpace.proj 2 V) * (EuclideanSpace.proj 2 V) -
        wCrossFunctional ξ V * wCrossFunctional ξ V = 0
      nlinarith [hA0, hB0]
    rw [bScreenWit_apply, hq_eq, ← hq_zero, hα_zero, hsig0, hV_norm]
    simp only [mul_zero, zero_mul, Real.exp_zero, Real.cosh_zero, one_mul, add_zero]
    constructor <;> linarith [sq_nonneg ‖V‖]
  · have hsinhc : q * (psiWit v * sinhcReal (q * psiWit v)) = Real.sinh (q * psiWit v) := by
      have : q * (psiWit v * sinhcReal (q * psiWit v)) =
          (q * psiWit v) * sinhcReal (q * psiWit v) := by ring
      rw [this, mul_sinhcReal]
    have hsig_eq : sigmaBilinS2 ξ V V = A - B := by
      rw [sigmaBilinS2_apply]; dsimp [A, B]; ring
    have hq_b : q * bScreenWit v ξ V V =
        Real.exp (2 * alphaWit v ξ + q * psiWit v) * A +
          Real.exp (2 * alphaWit v ξ - q * psiWit v) * B := by
      rw [bScreenWit_apply, hq_eq, hsig_eq, hV_norm]
      have h1 : q * (Real.exp (2 * alphaWit v ξ) *
          (Real.cosh (q * psiWit v) * ‖V‖ ^ 2 +
            psiWit v * sinhcReal (q * psiWit v) * (A - B))) =
          Real.exp (2 * alphaWit v ξ) *
            (Real.cosh (q * psiWit v) * (q * ‖V‖ ^ 2) +
              (q * (psiWit v * sinhcReal (q * psiWit v))) * (A - B)) := by ring
      rw [h1, ← hAB_sum, hsinhc, Real.cosh_eq, Real.sinh_eq]
      simp only [Real.exp_add, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
      ring
    have hqp_lo : -(1 / 2 : ℝ) ≤ q * psiWit v := by nlinarith
    have hqp_hi : q * psiWit v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 hψ1
    have he1_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * alphaWit v ξ + q * psiWit v) :=
      half_le_exp_of_neg_half_le (by linarith)
    have he1_hi : Real.exp (2 * alphaWit v ξ + q * psiWit v) ≤ 2 :=
      exp_le_two_of_le_three_fifths (by linarith)
    have he2_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * alphaWit v ξ - q * psiWit v) :=
      half_le_exp_of_neg_half_le (by linarith)
    have he2_hi : Real.exp (2 * alphaWit v ξ - q * psiWit v) ≤ 2 :=
      exp_le_two_of_le_three_fifths (by linarith)
    have hlo_A := mul_le_mul_of_nonneg_right he1_lo hA_nn
    have hlo_B := mul_le_mul_of_nonneg_right he2_lo hB_nn
    have hhi_A := mul_le_mul_of_nonneg_right he1_hi hA_nn
    have hhi_B := mul_le_mul_of_nonneg_right he2_hi hB_nn
    refine ⟨?_, ?_⟩
    · apply le_of_mul_le_mul_left _ hq_pos
      rw [hq_b]
      linarith [hAB_sum]
    · apply le_of_mul_le_mul_left _ hq_pos
      rw [hq_b]
      linarith [hAB_sum]

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
