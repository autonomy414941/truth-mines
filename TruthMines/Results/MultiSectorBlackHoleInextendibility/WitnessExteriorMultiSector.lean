module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessPowerLawFLRW
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessMilneCone
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TruthMines.Core.Geometry.Lorentzian.AtlasReference
import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalEscape

/-!
# Witness 4b-ii: Nontrivial Exterior-Complete Open-Future Multi-Sector Spacetime
# (and Shared Unit Round 2-Sphere `S2CornerWit` Infrastructure)

Section 1 builds the standalone unit round 2-sphere `(S2CornerWit, hS2CornerWit)` with its
two-chart stereographic maximal-atlas cover `eChartS2Corner` and ambient bilinear pullback
smoothness criterion (also used by Witness 4b-i in `WitnessPositiveAreaCorner.lean`).

Section 2 proves `exists_exterior_multiSector_witness` (Part 4b-ii): on the globally hyperbolic
power-law contracting spacetime `(Vec4, (flrwDiagData (1 / 2)).metric, (flrwDiagData (1 / 2)).timeOrient)`,
the nontrivial open future interior `B_int = {q : Vec4 | q 0 < 0}` (`∅ ≠ B_int ≠ Set.univ`,
corresponding to `τ ∈ (0, 1 / 2)`) simultaneously satisfies `IsOpenFutureSet4 T B_int`,
`IsExteriorTimelikeCompleteOutside4 g T B_int`, and
`Nonempty (MultiSectorBlackHoleInterior4 g T hS2CornerWit B_int)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators NNReal ENNReal RealInnerProductSpace

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: Unit Round 2-Sphere `S2CornerWit` and Ambient Bilinear Pullback Smoothness -/

/-- Unit 2-sphere `S² = Metric.sphere (0 : Vec3) 1 ⊂ ℝ³`. -/
abbrev S2CornerWit : Type := Metric.sphere (0 : Vec3) 1

instance instFactFinrankVec3_ms : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨@finrank_euclideanSpace_fin ℝ _ 3⟩

instance instConnectedSpaceS2CornerWit : ConnectedSpace S2CornerWit :=
  Subtype.connectedSpace
    (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, @finrank_euclideanSpace_fin ℝ _ 3]; norm_num)
      (0 : Vec3) zero_le_one)

instance instIsManifoldS2CornerWit : IsManifold I₂ ∞ S2CornerWit :=
  letI : IsManifold (𝓡 2) ω S2CornerWit := inferInstance
  @IsManifold.of_le ℝ _ Vec2 _ _ Vec2 _ I₂ S2CornerWit _ _ ∞ ω (by simp) inferInstance

/-- Isometric inclusion `ι_S2 : S2CornerWit → Vec3`. -/
def iotaS2Corner (ϑ : S2CornerWit) : Vec3 := ϑ.1

lemma contMDiff_iotaS2Corner : ContMDiff I₂ 𝓘(ℝ, Vec3) ∞ iotaS2Corner :=
  contMDiff_coe_sphere (E := Vec3) (n := 2) (m := ∞)

/-- Ambient differential `dι_S2 : T_ϑ S2CornerWit →L[ℝ] Vec3`. -/
def dIotaS2Corner (ϑ : S2CornerWit) : TangentSpace I₂ ϑ →L[ℝ] Vec3 :=
  mvfderiv I₂ iotaS2Corner ϑ

lemma dIotaS2Corner_apply (ϑ : S2CornerWit) (w : TangentSpace I₂ ϑ) :
    dIotaS2Corner ϑ w = mfderiv I₂ 𝓘(ℝ, Vec3) iotaS2Corner ϑ w := rfl

lemma injective_dIotaS2Corner (ϑ : S2CornerWit) :
    Function.Injective (dIotaS2Corner ϑ) :=
  injective_mvfderiv_subtypeVal_sphere (E := Vec3) (n := 2) ϑ

lemma inner_iotaS2Corner_dIotaS2Corner_self (ϑ : S2CornerWit) (w : TangentSpace I₂ ϑ) :
    ⟪iotaS2Corner ϑ, dIotaS2Corner ϑ w⟫ = 0 := by
  have hmem : dIotaS2Corner ϑ w ∈ (ℝ ∙ (ϑ : Vec3))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (E := Vec3) (n := 2) ϑ]
    exact ⟨w, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem

lemma norm_iotaS2Corner_sq (ϑ : S2CornerWit) :
    (iotaS2Corner ϑ 0) ^ 2 + (iotaS2Corner ϑ 1) ^ 2 + (iotaS2Corner ϑ 2) ^ 2 = 1 := by
  have h1 : ‖(ϑ : Vec3)‖ = 1 := norm_eq_of_mem_sphere ϑ
  have hsq : ‖(ϑ : Vec3)‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_three, iotaS2Corner, Real.norm_eq_abs, sq_abs] using hsq

/-- Trivialization of `dIotaS2Corner` against `trivializationAt` on `S2CornerWit`. -/
lemma dIotaS2Corner_comp_symmL (ϑ₀ ϑ : S2CornerWit)
    (hϑ : ϑ ∈ (chartAt Vec2 ϑ₀).source) :
    (dIotaS2Corner ϑ).comp ((trivializationAt Vec2 (TangentSpace I₂) ϑ₀).symmL ℝ ϑ) =
      fderiv ℝ (iotaS2Corner ∘ (chartAt Vec2 ϑ₀).symm) (chartAt Vec2 ϑ₀ ϑ) := by
  let c := chartAt Vec2 ϑ₀
  have hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit := IsManifold.chart_mem_maximalAtlas ϑ₀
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
  change (dIotaS2Corner ϑ (t.symmL ℝ ϑ v)) i =
    (fderiv ℝ (iotaS2Corner ∘ c.symm) (c ϑ) v) i
  rw [hfield]
  exact congrArg (fun x : Vec3 => x i) (AtlasChart.rate c hc hϑ iotaS2Corner v)

/-- Smoothness criterion for covariant `(0, 2)` tensor sections on `S2CornerWit` pulled back from
smooth ambient bilinear forms `B : P → Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ` along `pS : P → S2CornerWit`. -/
lemma contMDiffOn_pullbackBilinS2Corner
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {U : Set P} (hU : IsOpen U)
    {pS : P → S2CornerWit} (hpS : ContMDiffOn IP I₂ ∞ pS U)
    {B : P → Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ}
    (hB : ∀ u v : Vec3, ContMDiffOn IP 𝓘(ℝ, ℝ) ∞ (fun p => B p u v) U) :
    ContMDiffOn IP ((I₂).prod 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)) ∞
      (fun p : P =>
        TotalSpace.mk'
          (E := fun ϑ : S2CornerWit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ)
          (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) (pS p)
          ((B p).bilinearComp (dIotaS2Corner (pS p)) (dIotaS2Corner (pS p)))) U := by
  intro p₀ hp₀
  let sec : P → TotalSpace (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)
      (fun ϑ : S2CornerWit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ) := fun p =>
    TotalSpace.mk'
      (E := fun ϑ : S2CornerWit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ)
      (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) (pS p)
      ((B p).bilinearComp (dIotaS2Corner (pS p)) (dIotaS2Corner (pS p)))
  refine ((contMDiffAt_totalSpace (f := sec) (x₀ := p₀)).mpr
    ⟨(hpS p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀), ?_⟩).contMDiffWithinAt
  let ϑ₀ := pS p₀
  let c := chartAt Vec2 ϑ₀
  have hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit := IsManifold.chart_mem_maximalAtlas ϑ₀
  have hF_cd : ContDiffOn ℝ ∞ (fun y : Vec2 => fderiv ℝ (iotaS2Corner ∘ c.symm) y) c.target := by
    have hcomp : ContDiffOn ℝ ∞ (iotaS2Corner ∘ c.symm) c.target := by
      intro y hy
      exact ((contMDiff_iotaS2Corner (c.symm y)).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt
    exact hcomp.fderiv_of_isOpen c.open_target (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hcpS_at : ContMDiffAt IP I₂ ∞ (c ∘ pS) p₀ :=
    (contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source Vec2 ϑ₀)).comp p₀
      ((hpS p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀))
  have hL_at : ContMDiffAt IP 𝓘(ℝ, Vec2 →L[ℝ] Vec3) ∞
      (fun p => fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p))) p₀ :=
    ((hF_cd.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source Vec2 ϑ₀)))).contMDiffAt).comp
      p₀ hcpS_at
  let G : P → Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ := fun p =>
    (B p).bilinearComp
      (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)))
      (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)))
  have hG_entry : ∀ u v : Vec2, ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ (fun p => G p u v) p₀ := by
    intro u v
    have hLu : ContMDiffAt IP 𝓘(ℝ, Vec3) ∞
        (fun p => fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) u) p₀ :=
      (ContinuousLinearMap.apply ℝ Vec3 u).contDiff.contMDiff.contMDiffAt.comp p₀ hL_at
    have hLv : ContMDiffAt IP 𝓘(ℝ, Vec3) ∞
        (fun p => fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) v) p₀ :=
      (ContinuousLinearMap.apply ℝ Vec3 v).contDiff.contMDiff.contMDiffAt.comp p₀ hL_at
    have hsum : (fun p => G p u v) = fun p =>
        ∑ i : Fin 3, ∑ j : Fin 3,
          (EuclideanSpace.proj i (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) u) *
           EuclideanSpace.proj j (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) v)) *
          B p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      funext p
      dsimp [G, ContinuousLinearMap.bilinearComp]
      conv_lhs =>
        rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 3) ℝ)
              (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) u),
            ← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 3) ℝ)
              (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) v)]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
    have hi : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞
        (fun p => EuclideanSpace.proj i (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) u)) p₀ :=
      (EuclideanSpace.proj i).contDiff.contMDiff.contMDiffAt.comp p₀ hLu
    have hj : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞
        (fun p => EuclideanSpace.proj j (fderiv ℝ (iotaS2Corner ∘ c.symm) (c (pS p)) v)) p₀ :=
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
  · have htriv := dIotaS2Corner_comp_symmL ϑ₀ (pS p) hp
    have hu := DFunLike.congr_fun htriv u
    have hv := DFunLike.congr_fun htriv v
    dsimp [G, ContinuousLinearMap.bilinearComp] at hu hv ⊢
    rw [hu, hv]
  · exact False.elim (hcond ⟨hp, mem_univ _⟩)

/-- Unit round Riemannian metric `h_S2` on `S2CornerWit` induced by `ℝ³`. -/
def hS2CornerWit : PseudoRiemannianMetric I₂ S2CornerWit where
  form ϑ := (innerSL ℝ (E := Vec3)).bilinearComp (dIotaS2Corner ϑ) (dIotaS2Corner ϑ)
  smooth_form := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_pullbackBilinS2Corner isOpen_univ contMDiff_id.contMDiffOn
      (fun _ _ => contMDiffOn_const)
  symmetric _ u v := by
    change ⟪dIotaS2Corner _ u, dIotaS2Corner _ v⟫ = ⟪dIotaS2Corner _ v, dIotaS2Corner _ u⟫
    exact real_inner_comm _ _
  nondegenerate ϑ w₁ w₂ h := by
    have h0 : ⟪dIotaS2Corner ϑ (w₁ - w₂), dIotaS2Corner ϑ (w₁ - w₂)⟫ = 0 := by
      have h1 := DFunLike.congr_fun h (w₁ - w₂)
      change ⟪dIotaS2Corner ϑ w₁, dIotaS2Corner ϑ (w₁ - w₂)⟫ =
        ⟪dIotaS2Corner ϑ w₂, dIotaS2Corner ϑ (w₁ - w₂)⟫ at h1
      have hsub : ⟪dIotaS2Corner ϑ (w₁ - w₂), dIotaS2Corner ϑ (w₁ - w₂)⟫ =
          ⟪dIotaS2Corner ϑ w₁, dIotaS2Corner ϑ (w₁ - w₂)⟫ -
            ⟪dIotaS2Corner ϑ w₂, dIotaS2Corner ϑ (w₁ - w₂)⟫ := by
        rw [← inner_sub_left, ← map_sub]
      rw [hsub, h1, sub_self]
    exact sub_eq_zero.mp (injective_dIotaS2Corner ϑ
      ((inner_self_eq_zero.mp h0).trans (map_zero (dIotaS2Corner ϑ)).symm))

/-- North, South, and Equatorial `(1, 0, 0)` points on `S2CornerWit`. -/
def northPoleS2Corner : S2CornerWit :=
  ⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩

def southPoleS2Corner : S2CornerWit :=
  ⟨EuclideanSpace.single 2 (-1 : ℝ), by simp⟩

def equatorS2Corner : S2CornerWit :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

lemma northPoleS2Corner_ne_southPoleS2Corner : northPoleS2Corner ≠ southPoleS2Corner := by
  intro h
  have h2 := congrArg (fun p : S2CornerWit => (p : Vec3) 2) h
  simp [northPoleS2Corner, southPoleS2Corner] at h2
  linarith

/-- Two-chart stereographic maximal-atlas cover of `S2CornerWit`. -/
def eChartS2Corner (i : Fin 2) : OpenPartialHomeomorph S2CornerWit Vec2 :=
  if i.val = 0 then stereographic' 2 northPoleS2Corner else stereographic' 2 southPoleS2Corner

lemma eChartS2Corner_mem_maximalAtlas (i : Fin 2) :
    eChartS2Corner i ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit := by
  apply IsManifold.subset_maximalAtlas
  fin_cases i
  · exact ⟨northPoleS2Corner, rfl⟩
  · exact ⟨southPoleS2Corner, rfl⟩

lemma eChartS2Corner_cover : (⋃ i : Fin 2, (eChartS2Corner i).source) = Set.univ := by
  ext ϑ
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h : ϑ = northPoleS2Corner
  · refine ⟨1, ?_⟩
    subst h
    simp [eChartS2Corner, northPoleS2Corner_ne_southPoleS2Corner]
  · refine ⟨0, ?_⟩
    simp [eChartS2Corner, h]

/-! ## Section 2: Witness 4b-ii — Exterior-Complete Open-Future Multi-Sector Spacetime -/

private lemma tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove
    {f : ℝ → ℝ} {t₁ t_f : ℝ} (hlt : t₁ < t_f)
    (hmono : MonotoneOn f (Set.Ico t₁ t_f))
    (hbdd : BddAbove (f '' Set.Ico t₁ t_f)) :
    Tendsto f (𝓝[<] t_f) (𝓝 (sSup (f '' Set.Ico t₁ t_f))) := by
  let S := f '' Set.Ico t₁ t_f
  have hne : S.Nonempty := ⟨f t₁, t₁, ⟨le_rfl, hlt⟩, rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, ⟨s₀, hs₀, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  have hev : ∀ᶠ t in 𝓝[<] t_f, t ∈ Set.Ioo (max t₁ s₀) t_f := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (max_lt hlt hs₀.2)] with t ht hlt_f
    exact ⟨ht, hlt_f⟩
  filter_upwards [hev] with t ht
  have ht_ico : t ∈ Set.Ico t₁ t_f := ⟨(le_max_left t₁ s₀).trans ht.1.le, ht.2⟩
  have hle_sup : f t ≤ sSup S := le_csSup hbdd ⟨t, ht_ico, rfl⟩
  have hge_s₀ : f s₀ ≤ f t := hmono hs₀ ht_ico ((le_max_right t₁ s₀).trans ht.1.le)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_sup)]
  linarith

/-- Open future black-hole interior region `{q ∈ Vec4 : q 0 < 0}` (`τ ∈ (0, 1 / 2)`) inside the
`p = 1 / 2` power-law contracting spacetime on `Vec4`. -/
def flrwHalfInteriorSet4 : Set Vec4 :=
  {q : Vec4 | q 0 < 0}

private lemma flrwHalf_isOpenFutureSet :
    IsOpenFutureSet4 (flrwDiagData (1 / 2 : ℝ)).timeOrient flrwHalfInteriorSet4 := by
  refine ⟨isOpen_lt (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous continuous_const,
    fun p hp q hpq => ?_⟩
  obtain ⟨P⟩ := (flrwDiagData (1 / 2 : ℝ)).timeOrient.causalWithin_iff_nonempty_chain.mp
    ((flrwDiagData (1 / 2 : ℝ)).timeOrient.causalWithin_univ_iff.mpr hpq)
  have hle := (flrw_chain_trapping (1 / 2 : ℝ) (by norm_num) P).1
  exact lt_of_le_of_lt hle hp

private lemma flrwHalf_isExteriorTimelikeComplete :
    IsExteriorTimelikeCompleteOutside4
      (flrwDiagData (1 / 2 : ℝ)).metric
      (flrwDiagData (1 / 2 : ℝ)).timeOrient
      flrwHalfInteriorSet4 := by
  let g := (flrwDiagData (1 / 2 : ℝ)).metric
  let T := (flrwDiagData (1 / 2 : ℝ)).timeOrient
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : Vec4 → Type _) :=
    g.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat
  have hcompat : g.toPseudoRiemannianMetric.Compatible D :=
    g.toPseudoRiemannianMetric.adjusted_compatible AtlasConnection.chosenFlat
  have htor : D.torsion = 0 :=
    g.toPseudoRiemannianMetric.adjusted_torsion_free AtlasConnection.chosenFlat
      AtlasConnection.chosenFlat_torsion
  have hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U :=
    g.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hcompat htor
  refine ⟨D, hreg, hcompat, htor, fun u hu_out hu_tl hout t₀ ht₀ => ?_⟩
  by_contra hmiss
  let J := GeodesicFlow.geodesicTimeDomain D hreg u
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  obtain ⟨b, hb_pos, _, _, hcl, hb_not⟩ :=
    GeodesicFlow.exists_finite_future_endpoint D hreg u ht₀ hmiss
  have hγ0 : γ 0 = u.1 := by
    have hinit := GeodesicFlow.maximalGeodesic_initial D hreg u
    change (GeodesicFlow.tangentLift (E := Vec4) γ 0).proj = u.proj
    rw [hinit]
  have hu0_nn : 0 ≤ u.1 0 := not_lt.mp hu_out
  let K₀ : ℝ := 1 + (Real.rpow (sigmaCollar 1 0) (1 / 2 : ℝ))⁻¹
  have hK₀_pos : 0 < K₀ := by
    have h1 : 0 < Real.rpow (sigmaCollar 1 0) (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one 0) (1 / 2 : ℝ)
    change 0 < 1 + (Real.rpow (sigmaCollar 1 0) (1 / 2 : ℝ))⁻¹
    linarith [inv_pos.mpr h1]
  let R : ℝ := 2 * (K₀ * u.1 0) + 1
  let K_ball : Set Vec4 := Metric.closedBall u.1 R
  have htrap : ∀ s ∈ J, 0 ≤ s → γ s ∈ K_ball := by
    intro s hs hs_nn
    have hcaus0 : T.Causal (γ 0) (γ s) :=
      GeodesicFlow.geodesic_causal_between D hreg T hcompat u hu_tl.causal hu_tl.ne_zero
        (GeodesicFlow.geodesicTimeDomain_zero D hreg u) hs hs_nn
    rw [hγ0] at hcaus0
    obtain ⟨P⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hcaus0)
    obtain ⟨_, hP_img⟩ := flrw_chain_trapping (1 / 2 : ℝ) hp P
    obtain ⟨_, hs_le_u, hcoord⟩ := hP_img (γ s) P.finish_mem
    have hs0_nn : 0 ≤ (γ s) 0 := not_lt.mp (hout s hs_nn hs)
    have hK_le : 1 + (Real.rpow (sigmaCollar 1 ((γ s) 0)) (1 / 2 : ℝ))⁻¹ ≤ K₀ := by
      have h1 : 0 < Real.rpow (sigmaCollar 1 0) (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one 0) (1 / 2 : ℝ)
      exact add_le_add_right
        (inv_anti₀ h1
          (Real.rpow_le_rpow (sigmaCollar_pos zero_lt_one 0).le
            (monotone_sigmaCollar_one hs0_nn) hp.1.le))
        1
    have hKu_nn : 0 ≤ K₀ * u.1 0 := mul_nonneg hK₀_pos.le hu0_nn
    have hcoord_bd : ∀ μ : Fin 4, |(γ s) μ - u.1 μ| ≤ K₀ * u.1 0 := fun μ =>
      (hcoord μ).trans
        (mul_le_mul hK_le (by linarith [hs0_nn]) (sub_nonneg.mpr hs_le_u) hK₀_pos.le)
    have hnorm_sq : ‖γ s - u.1‖ ^ 2 ≤ (2 * (K₀ * u.1 0)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ μ : Fin 4, ‖(γ s - u.1) μ‖ ^ 2
          ≤ ∑ _μ : Fin 4, (K₀ * u.1 0) ^ 2 := by
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hKu_nn]
            exact hcoord_bd μ
        _ = (2 * (K₀ * u.1 0)) ^ 2 := by simp; ring
    have hnorm : ‖γ s - u.1‖ ≤ 2 * (K₀ * u.1 0) := by
      have h1 := Real.sqrt_le_sqrt hnorm_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [R]
    linarith
  have hesc := GeodesicFlow.geodesic_causal_base_escape T D hreg hcompat
    (flrw_stronglyCausal (1 / 2 : ℝ) hp) u hu_tl.causal hu_tl.ne_zero hcl hb_not
    (isCompact_closedBall u.1 R)
  have hpos_ev : ∀ᶠ s in 𝓝[J] b, 0 < s :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb_pos)
  have hneBot : (𝓝[J] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  obtain ⟨s, ⟨hs_notK, hs_pos⟩, hs_J⟩ :=
    ((hesc.and hpos_ev).and self_mem_nhdsWithin).exists
  exact hs_notK (htrap s hs_J hs_pos.le)

private lemma flrwHalf_multiSectorInterior :
    Nonempty (MultiSectorBlackHoleInterior4
      (flrwDiagData (1 / 2 : ℝ)).metric
      (flrwDiagData (1 / 2 : ℝ)).timeOrient
      hS2CornerWit
      flrwHalfInteriorSet4) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let g := (flrwDiagData (1 / 2 : ℝ)).metric
  let T := (flrwDiagData (1 / 2 : ℝ)).timeOrient
  let C := flrwContractingCollar4 (1 / 2 : ℝ) hp
  refine ⟨{
    hB_future := flrwHalf_isOpenFutureSet
    kasner_sector := fun _ => none
    contract_sector := fun _ => some C
    corner_sector := fun _ => none
    ch_sector := fun _ => none
    hexhaust := ?_
  }⟩
  intro t_a t_f c_speed C_speed γ_ray hta_lt hc_pos _ hγ_cm hγ_props h_inext
  let t₁ : ℝ := (t_a + t_f) / 2
  have ht₁_mem : t₁ ∈ Set.Ioo t_a t_f := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have hico_sub : Set.Ico t₁ t_f ⊆ Set.Ioo t_a t_f := fun t ht =>
    ⟨lt_of_lt_of_le ht₁_mem.1 ht.1, ht.2⟩
  let vVel : ℝ → Vec4 := fun t => (curveVelocity (I := I₄) γ_ray t : Vec4)
  have hγ_hd : ∀ t ∈ Set.Ioo t_a t_f, HasDerivAt γ_ray (vVel t) t := by
    intro t ht
    have hd : DifferentiableAt ℝ γ_ray t :=
      ((hγ_cm t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).contDiffAt.differentiableAt (by simp)
    have hvel : vVel t = deriv γ_ray t := by
      dsimp [vVel, curveVelocity]
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ γ_ray t (1 : ℝ) = deriv γ_ray t
      rw [hd.hasDerivAt.hasFDerivAt.fderiv]
      simp
    rw [hvel]
    exact hd.hasDerivAt
  have hμ_hd : ∀ (μ : Fin 4), ∀ t ∈ Set.Ioo t_a t_f,
      HasDerivAt (fun s => (γ_ray s) μ) ((vVel t) μ) t :=
    fun μ t ht =>
      (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_hd t ht)
  let τ_fn : ℝ → ℝ := fun t => sigmaCollar 1 ((γ_ray t) 0)
  let τ_d : ℝ → ℝ := fun t => dsigmaCollar 1 ((γ_ray t) 0) * (vVel t) 0
  let x_fn : ℝ → Vec3 := fun t => spatialProj4 (γ_ray t)
  have hτ_pos : ∀ t : ℝ, 0 < τ_fn t := fun t => sigmaCollar_pos zero_lt_one ((γ_ray t) 0)
  have hτ_lt1 : ∀ t : ℝ, τ_fn t < 1 := fun t => sigmaCollar_lt zero_lt_one ((γ_ray t) 0)
  have hτ_hd : ∀ t ∈ Set.Ioo t_a t_f, HasDerivAt τ_fn (τ_d t) t := fun t ht => by
    change HasDerivAt (sigmaCollar 1 ∘ fun s => (γ_ray s) 0) _ t
    exact HasDerivAt.comp t (hasDerivAt_sigmaCollar 1 ((γ_ray t) 0)) (hμ_hd 0 t ht)
  have hx_hd : ∀ (i : Fin 3), ∀ t ∈ Set.Ioo t_a t_f,
      HasDerivAt (fun s => (x_fn s) i) ((vVel t) i.succ) t :=
    fun i t ht => hμ_hd i.succ t ht
  have hspeed_bounds : ∀ t ∈ Set.Ioo t_a t_f,
      τ_d t < 0 ∧ ∀ i : Fin 3, |(vVel t) i.succ| ≤ -τ_d t / Real.sqrt (τ_fn t) := by
    intro t ht
    obtain ⟨_, hc_lo, _, hTv⟩ := hγ_props t ht
    have hds_pos : 0 < dsigmaCollar 1 ((γ_ray t) 0) :=
      dsigmaCollar_pos zero_lt_one ((γ_ray t) 0)
    have hTv_eval : g.form (γ_ray t) (T.field (γ_ray t)) (vVel t) =
        (dsigmaCollar 1 ((γ_ray t) 0)) ^ 2 * (vVel t) 0 := by
      change (flrwDiagData (1 / 2 : ℝ)).formAt (γ_ray t) (-basisVec4 0) (vVel t) = _
      rw [(flrwDiagData (1 / 2 : ℝ)).formAt_eval]
      simp [DiagCollarData4.modelScale, flrwDiagData, basisVec4_apply]
    rw [hTv_eval] at hTv
    have hv0_neg : (vVel t) 0 < 0 := by
      nlinarith [sq_pos_of_pos hds_pos, hTv]
    have hτd_neg : τ_d t < 0 := mul_neg_of_pos_of_neg hds_pos hv0_neg
    have hvv_eval : g.form (γ_ray t) (vVel t) (vVel t) =
        -(τ_d t) ^ 2 + τ_fn t * ((vVel t 1) ^ 2 + (vVel t 2) ^ 2 + (vVel t 3) ^ 2) := by
      change (flrwDiagData (1 / 2 : ℝ)).formAt (γ_ray t) (vVel t) (vVel t) = _
      rw [(flrwDiagData (1 / 2 : ℝ)).formAt_eval]
      simp only [Fin.sum_univ_four, DiagCollarData4.modelScale, flrwDiagData,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
      have hexp : Real.exp (2 * (1 / 2 * Real.log (sigmaCollar 1 ((γ_ray t) 0)))) =
          sigmaCollar 1 ((γ_ray t) 0) := by
        have h1 : 2 * (1 / 2 * Real.log (sigmaCollar 1 ((γ_ray t) 0))) =
            Real.log (sigmaCollar 1 ((γ_ray t) 0)) := by ring
        rw [h1, Real.exp_log (sigmaCollar_pos zero_lt_one ((γ_ray t) 0))]
      rw [hexp]
      dsimp [τ_d, τ_fn]
      ring
    rw [hvv_eval] at hc_lo
    refine ⟨hτd_neg, fun i => ?_⟩
    have hi_sq : ((vVel t) i.succ) ^ 2 ≤
        (vVel t 1) ^ 2 + (vVel t 2) ^ 2 + (vVel t 3) ^ 2 := by
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (vVel t 1), sq_nonneg (vVel t 2), sq_nonneg (vVel t 3)]
    have hmul_sq : (Real.sqrt (τ_fn t) * |(vVel t) i.succ|) ^ 2 ≤ (-τ_d t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hτ_pos t).le, sq_abs]
      calc τ_fn t * ((vVel t) i.succ) ^ 2
          ≤ τ_fn t * ((vVel t 1) ^ 2 + (vVel t 2) ^ 2 + (vVel t 3) ^ 2) :=
            mul_le_mul_of_nonneg_left hi_sq (hτ_pos t).le
        _ ≤ (-τ_d t) ^ 2 := by linarith [hc_pos, hc_lo]
    have hrt := Real.sqrt_le_sqrt hmul_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith [hτd_neg])] at hrt
    exact (le_div_iff₀' (Real.sqrt_pos.mpr (hτ_pos t))).mpr hrt
  have hmono_helper : ∀ (f f' : ℝ → ℝ),
      (∀ t ∈ Set.Ioo t_a t_f, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Ioo t_a t_f, 0 ≤ f' t) →
      MonotoneOn f (Set.Ico t₁ t_f) := by
    intro f f' hfd hnn
    refine (monotoneOn_of_deriv_nonneg (convex_Ioo t_a t_f) ?_ ?_ ?_).mono hico_sub
    · intro t ht; exact (hfd t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioo] at ht
      exact (hfd t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioo] at ht
      rw [(hfd t ht).deriv]
      exact hnn t ht
  -- `-\tau_fn` is monotone increasing and bounded above by `0` on `[t₁, t_f)`
  have hnegτ_mono : MonotoneOn (fun t => -τ_fn t) (Set.Ico t₁ t_f) :=
    hmono_helper (fun t => -τ_fn t) (fun t => -τ_d t)
      (fun t ht => (hτ_hd t ht).neg)
      (fun t ht => by linarith [(hspeed_bounds t ht).1])
  have hnegτ_bdd : BddAbove ((fun t => -τ_fn t) '' Set.Ico t₁ t_f) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; linarith [hτ_pos t]⟩
  let τ_lim : ℝ := -sSup ((fun t => -τ_fn t) '' Set.Ico t₁ t_f)
  have hτ_tend : Tendsto τ_fn (𝓝[<] t_f) (𝓝 τ_lim) := by
    have h1 := (tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove ht₁_mem.2 hnegτ_mono hnegτ_bdd).neg
    simpa [τ_lim] using h1
  have hτ_lim_le : ∀ t ∈ Set.Ico t₁ t_f, τ_lim ≤ τ_fn t := by
    intro t ht
    have hle : -τ_fn t ≤ sSup ((fun s => -τ_fn s) '' Set.Ico t₁ t_f) :=
      le_csSup hnegτ_bdd ⟨t, ht, rfl⟩
    dsimp [τ_lim]
    linarith
  -- Auxiliary monotone functions `f_plus i t = -2 * √(τ_fn t) + x_fn t i`
  let f_plus : Fin 3 → ℝ → ℝ := fun i t => -2 * Real.sqrt (τ_fn t) + (x_fn t) i
  let f_minus : Fin 3 → ℝ → ℝ := fun i t => -2 * Real.sqrt (τ_fn t) - (x_fn t) i
  have hsqrt_hd : ∀ t ∈ Set.Ioo t_a t_f,
      HasDerivAt (fun s => -2 * Real.sqrt (τ_fn s)) (-τ_d t / Real.sqrt (τ_fn t)) t := by
    intro t ht
    have h1 := ((hτ_hd t ht).sqrt (hτ_pos t).ne').const_mul (-2 : ℝ)
    refine h1.congr_deriv ?_
    have hne : Real.sqrt (τ_fn t) ≠ 0 := (Real.sqrt_pos.mpr (hτ_pos t)).ne'
    field_simp [hne]
  have hf_plus_mono : ∀ i : Fin 3, MonotoneOn (f_plus i) (Set.Ico t₁ t_f) := fun i =>
    hmono_helper (f_plus i) (fun t => -τ_d t / Real.sqrt (τ_fn t) + (vVel t) i.succ)
      (fun t ht => (hsqrt_hd t ht).add (hx_hd i t ht))
      (fun t ht => by
        have hb := abs_le.mp ((hspeed_bounds t ht).2 i)
        linarith [hb.1])
  have hf_minus_mono : ∀ i : Fin 3, MonotoneOn (f_minus i) (Set.Ico t₁ t_f) := fun i =>
    hmono_helper (f_minus i) (fun t => -τ_d t / Real.sqrt (τ_fn t) - (vVel t) i.succ)
      (fun t ht => (hsqrt_hd t ht).sub (hx_hd i t ht))
      (fun t ht => by
        have hb := abs_le.mp ((hspeed_bounds t ht).2 i)
        linarith [hb.2])
  have hf_plus_bdd : ∀ i : Fin 3, BddAbove (f_plus i '' Set.Ico t₁ t_f) := by
    intro i
    refine ⟨2 * Real.sqrt (τ_fn t₁) + (x_fn t₁) i, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hm := hf_minus_mono i ⟨le_rfl, ht₁_mem.2⟩ ht ht.1
    dsimp [f_plus, f_minus] at hm ⊢
    have hrt_nn : 0 ≤ Real.sqrt (τ_fn t) := Real.sqrt_nonneg _
    linarith
  let L_coord : Fin 3 → ℝ := fun i =>
    sSup (f_plus i '' Set.Ico t₁ t_f) + 2 * Real.sqrt τ_lim
  let x_lim : Vec3 :=
    L_coord 0 • EuclideanSpace.single 0 (1 : ℝ) +
    L_coord 1 • EuclideanSpace.single 1 (1 : ℝ) +
    L_coord 2 • EuclideanSpace.single 2 (1 : ℝ)
  have hx_coord_tend : ∀ i : Fin 3,
      Tendsto (fun t => (x_fn t) i) (𝓝[<] t_f) (𝓝 (L_coord i)) := by
    intro i
    have hfp := tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove ht₁_mem.2
      (hf_plus_mono i) (hf_plus_bdd i)
    have hrt : Tendsto (fun t => 2 * Real.sqrt (τ_fn t)) (𝓝[<] t_f) (𝓝 (2 * Real.sqrt τ_lim)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hτ_tend).const_mul 2
    have hsum := hfp.add hrt
    have heq : (fun t => f_plus i t + 2 * Real.sqrt (τ_fn t)) = fun t => (x_fn t) i := by
      funext t; dsimp [f_plus]; ring
    rwa [heq] at hsum
  have hx_tend : Tendsto x_fn (𝓝[<] t_f) (𝓝 x_lim) := by
    have heq : x_fn = fun t =>
        (x_fn t 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (x_fn t 1) • EuclideanSpace.single 1 (1 : ℝ) +
        (x_fn t 2) • EuclideanSpace.single 2 (1 : ℝ) := by
      funext t
      ext k
      fin_cases k <;> simp
    rw [heq]
    exact (((hx_coord_tend 0).smul_const _).add ((hx_coord_tend 1).smul_const _)).add
      ((hx_coord_tend 2).smul_const _)
  -- Rule out `0 < τ_lim` using inextendibility `h_inext`
  have hτ_lim_nonneg : 0 ≤ τ_lim := by
    have hne : ((fun t => -τ_fn t) '' Set.Ico t₁ t_f).Nonempty :=
      ⟨-τ_fn t₁, t₁, ⟨le_rfl, ht₁_mem.2⟩, rfl⟩
    have hsup_np : sSup ((fun t => -τ_fn t) '' Set.Ico t₁ t_f) ≤ 0 :=
      csSup_le hne (by rintro _ ⟨t, _, rfl⟩; linarith [hτ_pos t])
    dsimp [τ_lim]
    linarith
  have hτ_lim_zero : τ_lim = 0 := by
    by_contra hne0
    have hτ_lim_pos : 0 < τ_lim := lt_of_le_of_ne hτ_lim_nonneg (Ne.symm hne0)
    have hτ_lim_lt1 : τ_lim < 1 :=
      lt_of_le_of_lt (hτ_lim_le t₁ ⟨le_rfl, ht₁_mem.2⟩) (hτ_lt1 t₁)
    let y_lim : Vec4 := joinTimeSpatial4 τ_lim x_lim
    have hy_mem : y_lim ∈ C.chart.target := by
      rw [C.htarget]
      exact ⟨⟨hτ_lim_pos, hτ_lim_lt1⟩, Set.mem_univ _⟩
    have hchart_eq : ∀ t : ℝ, C.chart (γ_ray t) = joinTimeSpatial4 (τ_fn t) (x_fn t) :=
      fun _ => rfl
    have hchart_tend : Tendsto (fun t => C.chart (γ_ray t)) (𝓝[<] t_f) (𝓝 y_lim) := by
      have heq : (fun t => C.chart (γ_ray t)) = fun t =>
          τ_fn t • basisVec4 0 +
            ((x_fn t 0) • basisVec4 1 + (x_fn t 1) • basisVec4 2 + (x_fn t 2) • basisVec4 3) := by
        funext t
        rw [hchart_eq t, joinTimeSpatial4_eq_sum, Fin.sum_univ_three]
        rfl
      have hy_eq : y_lim =
          τ_lim • basisVec4 0 +
            ((x_lim 0) • basisVec4 1 + (x_lim 1) • basisVec4 2 + (x_lim 2) • basisVec4 3) := by
        dsimp only [y_lim]
        rw [joinTimeSpatial4_eq_sum, Fin.sum_univ_three]
        rfl
      have hxlim_c : ∀ i : Fin 3, x_lim i = L_coord i := by
        intro i; fin_cases i <;> simp [x_lim]
      rw [heq, hy_eq, hxlim_c 0, hxlim_c 1, hxlim_c 2]
      exact (hτ_tend.smul_const _).add
        ((((hx_coord_tend 0).smul_const _).add ((hx_coord_tend 1).smul_const _)).add
          ((hx_coord_tend 2).smul_const _))
    have hsymm_cont : ContinuousAt C.chart.symm y_lim :=
      C.chart.continuousOn_symm.continuousAt (C.chart.open_target.mem_nhds hy_mem)
    have hγ_tend : Tendsto γ_ray (𝓝[<] t_f) (𝓝 (C.chart.symm y_lim)) := by
      have hcomp := hsymm_cont.tendsto.comp hchart_tend
      have hleft : (C.chart.symm ∘ fun t => C.chart (γ_ray t)) = γ_ray :=
        funext fun t => C.chart.left_inv (Set.mem_univ (γ_ray t))
      rwa [hleft] at hcomp
    exact h_inext (C.chart.symm y_lim) hγ_tend
  rw [hτ_lim_zero] at hτ_tend
  exact Or.inr (Or.inl ⟨0, C, x_lim, t₁, rfl, Set.mem_univ _, ht₁_mem,
    fun _ _ => Set.mem_univ _, hτ_tend, hx_tend⟩)

/-- **Witness 4b-ii**: Globally hyperbolic 4D spacetime with a nontrivial open future black-hole
interior `∅ ≠ B_int ≠ Set.univ` simultaneously satisfying `IsExteriorTimelikeCompleteOutside4`
and `Nonempty (MultiSectorBlackHoleInterior4 g T h_S2 B_int)`. -/
theorem exists_exterior_multiSector_witness :
    ∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (B_int : Set M)
          (S2 : Type) (tsS : TopologicalSpace S2),
          letI : TopologicalSpace S2 := tsS
          ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
            (_ : ConnectedSpace S2) (_ : CompactSpace S2)
            (csS : ChartedSpace Vec2 S2),
            letI : ChartedSpace Vec2 S2 := csS
            ∃ (_ : IsManifold 𝓘(ℝ, Vec2) ∞ S2) (msS : MeasurableSpace S2),
              letI : MeasurableSpace S2 := msS
              ∃ (_ : BorelSpace S2)
                (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2),
                B_int.Nonempty ∧
                B_int ≠ Set.univ ∧
                IsGloballyHyperbolicSpacetime4 g T ∧
                IsOpenFutureSet4 T B_int ∧
                IsExteriorTimelikeCompleteOutside4 g T B_int ∧
                Nonempty (MultiSectorBlackHoleInterior4 g T h_S2 B_int) := by
  refine ⟨Vec4, inferInstance, inferInstance, inferInstance, inferInstance,
    (flrwDiagData (1 / 2 : ℝ)).metric, (flrwDiagData (1 / 2 : ℝ)).timeOrient,
    flrwHalfInteriorSet4,
    S2CornerWit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hS2CornerWit,
    ?_, ?_, flrw_globallyHyperbolic (1 / 2 : ℝ) (by norm_num),
    flrwHalf_isOpenFutureSet, flrwHalf_isExteriorTimelikeComplete,
    flrwHalf_multiSectorInterior⟩
  · refine ⟨(-1 : ℝ) • basisVec4 0, ?_⟩
    change ((-1 : ℝ) • basisVec4 0) 0 < 0
    simp
  · intro h
    have h0 : (0 : Vec4) ∈ flrwHalfInteriorSet4 := by rw [h]; trivial
    change (0 : Vec4) 0 < 0 at h0
    simp at h0

end TruthMines.Results.MultiSectorBlackHoleInextendibility
