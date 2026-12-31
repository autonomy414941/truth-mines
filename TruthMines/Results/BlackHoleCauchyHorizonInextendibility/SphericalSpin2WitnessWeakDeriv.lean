module

public import TruthMines.Results.StrongCosmicCensorship.ReflectionExtension
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2WitnessSpacetime

/-!
# Maximal-Atlas `W^{1,1}_loc` Weak Derivatives for the Reflected Spherical Witness

Proves `hasWeakChartDerivatives_gExtWit : HasWeakChartDerivativesInLpLoc4 (1 : ℝ≥0∞) gExtWit` and
`isProperC0W11_gExtWit : IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) gWit gExtWit ιWit` across the full
maximal `C^∞` atlas of `MExtWit`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators NNReal ENNReal RealInnerProductSpace

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 spatialProj4_joinTimeSpatial4)

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-- Two-sided collar model open domain `{z ∈ Vec4 | -1 < z 0 ∧ -δ0Wit < z 1 ∧ z 1 < δ0Wit}`. -/
abbrev ExtDomWit : Type :=
  TruthMines.StrongCosmicCensorship.extHorizonDomain4 δ0Wit

/-- Smooth angular projection `MExtWit → S2Wit`, `x ↦ xiSpatial4 x`. -/
def thetaSpatialExt (x : MExtWit) : S2Wit :=
  Set.codRestrict (fun y : MExtWit => xiSpatial4 (y : Vec4))
    (Metric.sphere (0 : Vec3) 1)
    (fun y => xiSpatial4_mem_sphere (rSpatial4_pos_of_mem_ext y.2)) x

@[simp] lemma coe_thetaSpatialExt (x : MExtWit) :
    (thetaSpatialExt x : Vec3) = xiSpatial4 (x : Vec4) := rfl

@[simp] lemma iotaS2Wit_thetaSpatialExt (x : MExtWit) :
    iotaS2Wit (thetaSpatialExt x) = xiSpatial4 (x : Vec4) := rfl

lemma contMDiff_thetaSpatialExt : ContMDiff I₄ I₂ ∞ thetaSpatialExt := by
  have hopen : IsOpen {w : Vec4 | 0 < rSpatial4 w} :=
    isOpen_lt continuous_const continuous_rSpatial4
  have hxi : ContMDiff I₄ 𝓘(ℝ, Vec3) ∞ (fun y : MExtWit => xiSpatial4 (y : Vec4)) :=
    fun x => ((contDiffOn_xiSpatial4.contDiffAt
      (hopen.mem_nhds (rSpatial4_pos_of_mem_ext x.2))).contMDiffAt).comp x
      (contMDiff_val_opens shellOpenExt x)
  exact hxi.codRestrict_sphere (n := 2)
    (fun y => xiSpatial4_mem_sphere (rSpatial4_pos_of_mem_ext y.2))

/-- Ambient vector map `(u, v, y) ↦ joinTimeSpatial4 u ((2 + v) • ι_S2 (e_i⁻¹ y))`. -/
def shellSymmVec (i : Fin 2) (z : Vec4) : Vec4 :=
  joinTimeSpatial4 (z 0) ((2 + z 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 z)))

lemma rSpatial4_shellSymmVec (i : Fin 2) {z : Vec4} (hv : -δ0Wit < z 1) :
    rSpatial4 (shellSymmVec i z) = 2 + z 1 := by
  have hpos : 0 < 2 + z 1 := by linarith [δ0Wit_lt_one]
  dsimp [shellSymmVec, iotaS2Wit]
  rw [rSpatial4_eq_norm, spatialProj4_joinTimeSpatial4, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos, norm_eq_of_mem_sphere ((eChartS2Wit i).symm (angProj4 z)), mul_one]

lemma xiSpatial4_shellSymmVec (i : Fin 2) {z : Vec4} (hv : -δ0Wit < z 1) :
    xiSpatial4 (shellSymmVec i z) = iotaS2Wit ((eChartS2Wit i).symm (angProj4 z)) := by
  have hpos : 0 < 2 + z 1 := by linarith [δ0Wit_lt_one]
  unfold xiSpatial4
  rw [rSpatial4_shellSymmVec i hv]
  dsimp [shellSymmVec]
  rw [spatialProj4_joinTimeSpatial4, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

lemma shellSymmVec_mem_ext (i : Fin 2) {z : ExtDomWit} (hu1 : (z : Vec4) 0 < 1) :
    shellSymmVec i (z : Vec4) ∈ (shellOpenExt : Set Vec4) := by
  have hr := rSpatial4_shellSymmVec i z.2.2.1
  exact ⟨z.2.1, hu1, by rw [hr]; linarith [z.2.2.1], by rw [hr]; linarith [z.2.2.2]⟩

/-- Ambient collar coordinate map `x ↦ (u, r(x) - 2, e_i(ϑ(x))) ∈ ExtDomWit`. -/
def shellChartExtInv (i : Fin 2) (x : MExtWit) : ExtDomWit :=
  ⟨mkCollarVec4 ((x : Vec4) 0) (rSpatial4 (x : Vec4) - 2) (eChartS2Wit i (thetaSpatialExt x)),
    ⟨x.2.1, by simp; linarith [x.2.2.2.1], by simp; linarith [x.2.2.2.2]⟩⟩

/-- Smooth partial homeomorphism from `ExtDomWit` onto the `i`-th stereographic shell open set of
`MExtWit`, aligning coordinate `1` with `rSpatial4 x - 2`. -/
def shellChartExtSymm (i : Fin 2) : OpenPartialHomeomorph ExtDomWit MExtWit where
  toFun z :=
    if hz : (z : Vec4) 0 < 1 then
      ⟨shellSymmVec i (z : Vec4), shellSymmVec_mem_ext i hz⟩
    else horizonPointExtWit
  invFun := shellChartExtInv i
  source := {z : ExtDomWit | (z : Vec4) 0 < 1 ∧ angProj4 (z : Vec4) ∈ (eChartS2Wit i).target}
  target := {x : MExtWit | thetaSpatialExt x ∈ (eChartS2Wit i).source}
  map_source' z hz := by
    have hz1 : (z : Vec4) 0 < 1 := hz.1
    have hz2 : angProj4 (z : Vec4) ∈ (eChartS2Wit i).target := hz.2
    simp only [hz1, ↓reduceDIte]
    show thetaSpatialExt ⟨shellSymmVec i (z : Vec4), shellSymmVec_mem_ext i hz1⟩ ∈
      (eChartS2Wit i).source
    have hθ : thetaSpatialExt ⟨shellSymmVec i (z : Vec4), shellSymmVec_mem_ext i hz1⟩ =
        (eChartS2Wit i).symm (angProj4 (z : Vec4)) := by
      ext k
      change xiSpatial4 (shellSymmVec i (z : Vec4)) k = _
      rw [xiSpatial4_shellSymmVec i z.2.2.1]; rfl
    rw [hθ]
    exact (eChartS2Wit i).map_target hz2
  map_target' x hx := by
    have hx' : thetaSpatialExt x ∈ (eChartS2Wit i).source := hx
    show ((shellChartExtInv i x : ExtDomWit) : Vec4) 0 < 1 ∧
      angProj4 ((shellChartExtInv i x : ExtDomWit) : Vec4) ∈ (eChartS2Wit i).target
    dsimp only [shellChartExtInv]
    refine ⟨x.2.2.1, ?_⟩
    rw [angProj4_mkCollarVec4]
    exact (eChartS2Wit i).map_source hx'
  left_inv' z hz := by
    have hz1 : (z : Vec4) 0 < 1 := hz.1
    have hz2 : angProj4 (z : Vec4) ∈ (eChartS2Wit i).target := hz.2
    simp only [hz1, ↓reduceDIte]
    apply Subtype.ext
    dsimp only [shellChartExtInv]
    have hr := rSpatial4_shellSymmVec i z.2.2.1
    have hθ : thetaSpatialExt ⟨shellSymmVec i (z : Vec4), shellSymmVec_mem_ext i hz1⟩ =
        (eChartS2Wit i).symm (angProj4 (z : Vec4)) := by
      ext k
      change xiSpatial4 (shellSymmVec i (z : Vec4)) k = _
      rw [xiSpatial4_shellSymmVec i z.2.2.1]; rfl
    have hu0 : (shellSymmVec i (z : Vec4)) 0 = (z : Vec4) 0 := rfl
    rw [hu0, hr, add_sub_cancel_left, hθ, (eChartS2Wit i).right_inv hz2, mkCollarVec4_eta]
  right_inv' x hx := by
    have hx' : thetaSpatialExt x ∈ (eChartS2Wit i).source := hx
    have hu1 : ((shellChartExtInv i x : ExtDomWit) : Vec4) 0 < 1 := x.2.2.1
    simp only [hu1, ↓reduceDIte]
    apply Subtype.ext
    dsimp only [shellChartExtInv, shellSymmVec]
    rw [mkCollarVec4_zero, mkCollarVec4_one, angProj4_mkCollarVec4,
      (eChartS2Wit i).left_inv hx', iotaS2Wit_thetaSpatialExt]
    have hr_pos := rSpatial4_pos_of_mem_ext x.2
    have hsp : (2 + (rSpatial4 (x : Vec4) - 2)) • xiSpatial4 (x : Vec4) =
        spatialProj4 (x : Vec4) := by
      have h2 : 2 + (rSpatial4 (x : Vec4) - 2) = rSpatial4 (x : Vec4) := by ring
      rw [h2]
      unfold xiSpatial4
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [hsp, joinTimeSpatial4_eta]
  open_source := by
    have c0 : Continuous (fun z : ExtDomWit => (z : Vec4) 0) :=
      (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    have cang : Continuous (fun z : ExtDomWit => angProj4 (z : Vec4)) :=
      continuous_angProj4.comp continuous_subtype_val
    exact (isOpen_lt c0 continuous_const).inter ((eChartS2Wit i).open_target.preimage cang)
  open_target := (eChartS2Wit i).open_source.preimage contMDiff_thetaSpatialExt.continuous
  continuousOn_toFun := by
    intro z hz
    have hopen_u1 : IsOpen {z' : ExtDomWit | (z' : Vec4) 0 < 1} :=
      isOpen_lt ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
        continuous_const
    have hsymm_at : ContinuousAt (eChartS2Wit i).symm (angProj4 (z : Vec4)) :=
      (eChartS2Wit i).continuousOn_symm.continuousAt ((eChartS2Wit i).open_target.mem_nhds hz.2)
    have hang_cont : Continuous (fun z' : ExtDomWit => angProj4 (z' : Vec4)) :=
      continuous_angProj4.comp continuous_subtype_val
    have hcomp_symm : ContinuousAt
        (fun z' : ExtDomWit => (eChartS2Wit i).symm (angProj4 (z' : Vec4))) z :=
      ContinuousAt.comp (g := (eChartS2Wit i).symm)
        (f := fun z' : ExtDomWit => angProj4 (z' : Vec4)) hsymm_at hang_cont.continuousAt
    have hiota_at : ContinuousAt
        (fun z' : ExtDomWit => iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) z :=
      ContinuousAt.comp (g := iotaS2Wit) contMDiff_iotaS2Wit.continuous.continuousAt hcomp_symm
    have hu_cont : ContinuousAt (fun z' : ExtDomWit => (z' : Vec4) 0) z :=
      ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).continuousAt
    have hr_cont : ContinuousAt (fun z' : ExtDomWit => 2 + (z' : Vec4) 1) z :=
      (continuous_const.add
        ((EuclideanSpace.proj 1 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)).continuousAt
    have hvec_at : ContinuousAt (fun z' : ExtDomWit => shellSymmVec i (z' : Vec4)) z := by
      have heq : (fun z' : ExtDomWit => shellSymmVec i (z' : Vec4)) =
          fun z' : ExtDomWit =>
            joinTimeSpatialCLM4 ((z' : Vec4) 0,
              (2 + (z' : Vec4) 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) :=
        funext fun z' => (joinTimeSpatialCLM4_apply _ _).symm
      rw [heq]
      exact ContinuousAt.comp (g := joinTimeSpatialCLM4)
        joinTimeSpatialCLM4.continuous.continuousAt (hu_cont.prodMk (hr_cont.smul hiota_at))
    have hval_at : ContinuousAt (Subtype.val ∘ fun z' : ExtDomWit =>
        if h : (z' : Vec4) 0 < 1 then
          (⟨shellSymmVec i (z' : Vec4), shellSymmVec_mem_ext i h⟩ : MExtWit)
        else horizonPointExtWit) z := by
      refine hvec_at.congr ?_
      filter_upwards [hopen_u1.mem_nhds hz.1] with z' hz'
      simp only [Function.comp_apply, hz', ↓reduceDIte]
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hval_at).continuousWithinAt
  continuousOn_invFun := by
    intro x hx
    have hx' : thetaSpatialExt x ∈ (eChartS2Wit i).source := hx
    have hu : ContinuousAt (fun x' : MExtWit => (x' : Vec4) 0) x :=
      ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).continuousAt
    have hv : ContinuousAt (fun x' : MExtWit => rSpatial4 (x' : Vec4) - 2) x :=
      ((continuous_rSpatial4.comp continuous_subtype_val).sub continuous_const).continuousAt
    have hy : ContinuousAt (fun x' : MExtWit => eChartS2Wit i (thetaSpatialExt x')) x :=
      ContinuousAt.comp (g := eChartS2Wit i)
        ((eChartS2Wit i).continuousOn.continuousAt ((eChartS2Wit i).open_source.mem_nhds hx'))
        contMDiff_thetaSpatialExt.continuous.continuousAt
    have hmk_eq : ∀ u v : ℝ, ∀ y : Vec2,
        mkCollarVec4 u v y =
          u • basisVec4 0 + v • basisVec4 1 + (y 0) • basisVec4 2 + (y 1) • basisVec4 3 := by
      intro u v y; ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4]
    have hval_at : ContinuousAt (fun x' : MExtWit => ((shellChartExtInv i x' : ExtDomWit) : Vec4)) x := by
      have heq : (fun x' : MExtWit => ((shellChartExtInv i x' : ExtDomWit) : Vec4)) =
          fun x' : MExtWit =>
            (x' : Vec4) 0 • basisVec4 0 + (rSpatial4 (x' : Vec4) - 2) • basisVec4 1 +
              (eChartS2Wit i (thetaSpatialExt x') 0) • basisVec4 2 +
              (eChartS2Wit i (thetaSpatialExt x') 1) • basisVec4 3 :=
        funext fun x' => hmk_eq _ _ _
      rw [heq]
      have hy0 := ContinuousAt.comp (g := (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ))
        (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous.continuousAt hy
      have hy1 := ContinuousAt.comp (g := (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ))
        (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous.continuousAt hy
      exact (((hu.smul continuousAt_const).add (hv.smul continuousAt_const)).add
        (hy0.smul continuousAt_const)).add (hy1.smul continuousAt_const)
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hval_at).continuousWithinAt

private lemma contMDiffAt_opens_of_val {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [ChartedSpace H M]
    {U : TopologicalSpace.Opens Vec4} {g : M → U} {x₀ : M}
    (hg : ContMDiffAt IM I₄ ∞ (fun x : M => (g x : Vec4)) x₀) :
    ContMDiffAt IM I₄ ∞ g x₀ := by
  let y₀ : U := g x₀
  have hy_tgt : (y₀ : Vec4) ∈ (chartAt Vec4 y₀).target :=
    (chartAt Vec4 y₀).map_source (mem_chart_source Vec4 y₀)
  have hsymm : ContMDiffAt I₄ I₄ ∞ (chartAt Vec4 y₀).symm (y₀ : Vec4) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y₀) hy_tgt
  have hcomp : ContMDiffAt IM I₄ ∞ ((chartAt Vec4 y₀).symm ∘ fun x => (g x : Vec4)) x₀ :=
    hsymm.comp x₀ hg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((chartAt Vec4 y₀).open_target.mem_nhds hy_tgt)] with x hx
  exact Subtype.ext ((chartAt Vec4 y₀).right_inv hx).symm

lemma contMDiffAt_shellChartExtSymm (i : Fin 2) {z : ExtDomWit}
    (hz : z ∈ (shellChartExtSymm i).source) :
    ContMDiffAt I₄ I₄ ∞ (shellChartExtSymm i) z := by
  apply contMDiffAt_opens_of_val
  have hz1 : (z : Vec4) 0 < 1 := hz.1
  have hz2 : angProj4 (z : Vec4) ∈ (eChartS2Wit i).target := hz.2
  have hopen_u1 : IsOpen {z' : ExtDomWit | (z' : Vec4) 0 < 1} :=
    isOpen_lt ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
      continuous_const
  have hval_z : ContMDiffAt I₄ I₄ ∞ (Subtype.val : ExtDomWit → Vec4) z :=
    contMDiff_val_opens (TruthMines.StrongCosmicCensorship.extHorizonDomain4 δ0Wit) z
  have hu : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun z' : ExtDomWit => (z' : Vec4) 0) z :=
    (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp z hval_z
  have hv : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun z' : ExtDomWit => 2 + (z' : Vec4) 1) z :=
    contMDiffAt_const.add
      ((EuclideanSpace.proj 1 : Vec4 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp z hval_z)
  have hang : ContMDiffAt I₄ I₂ ∞ (fun z' : ExtDomWit => angProj4 (z' : Vec4)) z :=
    contDiff_angProj4.contMDiff.contMDiffAt.comp z hval_z
  have hsymm : ContMDiffAt I₂ I₂ ∞ (eChartS2Wit i).symm (angProj4 (z : Vec4)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (eChartS2Wit_mem_maximalAtlas i) hz2
  have hiota : ContMDiffAt I₄ 𝓘(ℝ, Vec3) ∞
      (fun z' : ExtDomWit => iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) z :=
    (contMDiff_iotaS2Wit _).comp z (hsymm.comp z hang)
  have hsp : ContMDiffAt I₄ 𝓘(ℝ, Vec3) ∞
      (fun z' : ExtDomWit =>
        (2 + (z' : Vec4) 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) z :=
    hv.smul hiota
  have hsp_k : ∀ k : Fin 3, ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun z' : ExtDomWit =>
        ((2 + (z' : Vec4) 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) k) z :=
    fun k => (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp z hsp
  have hjoin_eq : ∀ t : ℝ, ∀ w : Vec3,
      joinTimeSpatial4 t w =
        t • basisVec4 0 + (w 0) • basisVec4 1 + (w 1) • basisVec4 2 + (w 2) • basisVec4 3 := by
    intro t w; ext μ; fin_cases μ <;> simp [joinTimeSpatial4, basisVec4] <;> rfl
  have hvec : ContMDiffAt I₄ I₄ ∞ (fun z' : ExtDomWit => shellSymmVec i (z' : Vec4)) z := by
    have heq : (fun z' : ExtDomWit => shellSymmVec i (z' : Vec4)) =
        fun z' : ExtDomWit =>
          (z' : Vec4) 0 • basisVec4 0 +
            (((2 + (z' : Vec4) 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) 0) •
              basisVec4 1 +
            (((2 + (z' : Vec4) 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) 1) •
              basisVec4 2 +
            (((2 + (z' : Vec4) 1) • iotaS2Wit ((eChartS2Wit i).symm (angProj4 (z' : Vec4)))) 2) •
              basisVec4 3 :=
      funext fun z' => hjoin_eq _ _
    rw [heq]
    exact (((hu.smul contMDiffAt_const).add ((hsp_k 0).smul contMDiffAt_const)).add
      ((hsp_k 1).smul contMDiffAt_const)).add ((hsp_k 2).smul contMDiffAt_const)
  refine hvec.congr_of_eventuallyEq ?_
  filter_upwards [hopen_u1.mem_nhds hz1] with z' hz'
  dsimp [shellChartExtSymm]
  simp only [hz', ↓reduceDIte]

lemma contMDiffAt_shellChartExtSymm_symm (i : Fin 2) {x : MExtWit}
    (hx : x ∈ (shellChartExtSymm i).target) :
    ContMDiffAt I₄ I₄ ∞ (shellChartExtSymm i).symm x := by
  have hx' : thetaSpatialExt x ∈ (eChartS2Wit i).source := hx
  apply contMDiffAt_opens_of_val
  have hval_x : ContMDiffAt I₄ I₄ ∞ (Subtype.val : MExtWit → Vec4) x :=
    contMDiff_val_opens shellOpenExt x
  have hopen_r : IsOpen {w : Vec4 | 0 < rSpatial4 w} :=
    isOpen_lt continuous_const continuous_rSpatial4
  have hu : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun x' : MExtWit => (x' : Vec4) 0) x :=
    (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp x hval_x
  have hv : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun x' : MExtWit => rSpatial4 (x' : Vec4) - 2) x :=
    (((contDiffOn_rSpatial4.contDiffAt
      (hopen_r.mem_nhds (rSpatial4_pos_of_mem_ext x.2))).contMDiffAt).comp x hval_x).sub
      contMDiffAt_const
  have hy : ContMDiffAt I₄ I₂ ∞ (fun x' : MExtWit => eChartS2Wit i (thetaSpatialExt x')) x :=
    (contMDiffAt_of_mem_maximalAtlas (eChartS2Wit_mem_maximalAtlas i) hx').comp x
      (contMDiff_thetaSpatialExt x)
  have hy0 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun x' : MExtWit => eChartS2Wit i (thetaSpatialExt x') 0) x :=
    (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp x hy
  have hy1 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun x' : MExtWit => eChartS2Wit i (thetaSpatialExt x') 1) x :=
    (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp x hy
  have hmk_eq : ∀ u v : ℝ, ∀ y : Vec2,
      mkCollarVec4 u v y =
        u • basisVec4 0 + v • basisVec4 1 + (y 0) • basisVec4 2 + (y 1) • basisVec4 3 := by
    intro u v y; ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4]
  have heq : (fun x' : MExtWit => (((shellChartExtSymm i).symm x' : ExtDomWit) : Vec4)) =
      fun x' : MExtWit =>
        (x' : Vec4) 0 • basisVec4 0 + (rSpatial4 (x' : Vec4) - 2) • basisVec4 1 +
          (eChartS2Wit i (thetaSpatialExt x') 0) • basisVec4 2 +
          (eChartS2Wit i (thetaSpatialExt x') 1) • basisVec4 3 :=
    funext fun x' => hmk_eq _ _ _
  rw [heq]
  exact (((hu.smul contMDiffAt_const).add (hv.smul contMDiffAt_const)).add
    (hy0.smul contMDiffAt_const)).add (hy1.smul contMDiffAt_const)

/-- Composed chart `(shellChartExtSymm i).trans c` on `ExtDomWit` belonging to the maximal `C^∞`
atlas of `ExtDomWit`. -/
lemma shellTransChart_mem_maximalAtlas (i : Fin 2)
    {c : OpenPartialHomeomorph MExtWit Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ MExtWit) :
    ((shellChartExtSymm i).trans c) ∈ IsManifold.maximalAtlas I₄ ∞ ExtDomWit := by
  let ci := (shellChartExtSymm i).trans c
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn ci ?_ ?_
  · intro z hz
    have hz1 : z ∈ (shellChartExtSymm i).source := hz.1
    have hz2 : shellChartExtSymm i z ∈ c.source := hz.2
    exact ((contMDiffAt_of_mem_maximalAtlas hc hz2).comp z
      (contMDiffAt_shellChartExtSymm i hz1)).contMDiffWithinAt
  · intro y hy
    have hy1 : y ∈ c.target := hy.1
    have hy2 : c.symm y ∈ (shellChartExtSymm i).target := hy.2
    exact ((contMDiffAt_shellChartExtSymm_symm i hy2).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas hc hy1)).contMDiffWithinAt

lemma shellTransChart_target_cover (c : OpenPartialHomeomorph MExtWit Vec4) :
    c.target ⊆ ((shellChartExtSymm 0).trans c).target ∪ ((shellChartExtSymm 1).trans c).target := by
  intro y hy
  have hcov : thetaSpatialExt (c.symm y) ∈ ⋃ i : Fin 2, (eChartS2Wit i).source := by
    rw [eChartS2Wit_cover]; exact mem_univ _
  rw [mem_iUnion] at hcov
  rcases hcov with ⟨i, hi⟩
  fin_cases i
  · left
    show y ∈ c.target ∧ thetaSpatialExt (c.symm y) ∈ (eChartS2Wit 0).source
    exact ⟨hy, hi⟩
  · right
    show y ∈ c.target ∧ thetaSpatialExt (c.symm y) ∈ (eChartS2Wit 1).source
    exact ⟨hy, hi⟩

lemma shellTransChart_symm_coord1 (i : Fin 2) (c : OpenPartialHomeomorph MExtWit Vec4) (y : Vec4) :
    ((((shellChartExtSymm i).trans c).symm y : ExtDomWit) : Vec4) 1 =
      rSpatial4 (c.symm y : Vec4) - 2 := by
  simp only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
  rfl

/-- Splitting any compact `K ⊆ U₀ ∪ U₁` in `Vec4` into two compact subsets `K₀ ⊆ U₀`, `K₁ ⊆ U₁`
with `K = K₀ ∪ K₁`. -/
private lemma exists_compact_union_split {K U₀ U₁ : Set Vec4}
    (hK : IsCompact K) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hcov : K ⊆ U₀ ∪ U₁) :
    ∃ K₀ K₁ : Set Vec4,
      IsCompact K₀ ∧ K₀ ⊆ U₀ ∧ IsCompact K₁ ∧ K₁ ⊆ U₁ ∧ K = K₀ ∪ K₁ := by
  let F₀ : Set Vec4 := K ∩ U₁ᶜ
  let F₁ : Set Vec4 := K ∩ U₀ᶜ
  have hF₀_closed : IsClosed F₀ := hK.isClosed.inter hU₁.isClosed_compl
  have hF₁_closed : IsClosed F₁ := hK.isClosed.inter hU₀.isClosed_compl
  have hdisj : Disjoint F₀ F₁ := Set.disjoint_left.mpr fun y ⟨hyK, hy1⟩ ⟨_, hy0⟩ => by
    rcases hcov hyK with h0 | h1
    · exact hy0 h0
    · exact hy1 h1
  obtain ⟨V₀, V₁, hV₀_open, hV₁_open, hF₀_V₀, hF₁_V₁, hdisjV⟩ :=
    normal_separation hF₀_closed hF₁_closed hdisj
  refine ⟨K ∩ V₁ᶜ, K ∩ V₀ᶜ, hK.inter_right hV₁_open.isClosed_compl, ?_,
    hK.inter_right hV₀_open.isClosed_compl, ?_, ?_⟩
  · intro y ⟨hyK, hyV1⟩
    by_contra hyU0
    exact hyV1 (hF₁_V₁ ⟨hyK, hyU0⟩)
  · intro y ⟨hyK, hyV0⟩
    by_contra hyU1
    exact hyV0 (hF₀_V₀ ⟨hyK, hyU1⟩)
  · ext y
    constructor
    · intro hyK
      by_cases hyV1 : y ∈ V₁
      · right; exact ⟨hyK, Set.disjoint_right.mp hdisjV hyV1⟩
      · left; exact ⟨hyK, hyV1⟩
    · rintro (⟨hyK, _⟩ | ⟨hyK, _⟩) <;> exact hyK

/-- The horizon pull-back `{y ∈ K | rSpatial4 (c.symm y) - 2 = 0}` has four-dimensional Lebesgue
measure zero in every smooth maximal-atlas chart `c` of `MExtWit`. -/
lemma volume_rSpatial4_eq_two_zero
    {c : OpenPartialHomeomorph MExtWit Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ MExtWit)
    {K : Set Vec4} (hK : IsCompact K) (hKc : K ⊆ c.target) :
    (volume : Measure Vec4) {y ∈ K | rSpatial4 (c.symm y : Vec4) - 2 = 0} = 0 := by
  let c₀ := (shellChartExtSymm 0).trans c
  let c₁ := (shellChartExtSymm 1).trans c
  obtain ⟨K₀, K₁, hK₀, hK₀_sub, hK₁, hK₁_sub, hK_eq⟩ :=
    exists_compact_union_split hK c₀.open_target c₁.open_target
      (hKc.trans (shellTransChart_target_cover c))
  have h0 := TruthMines.StrongCosmicCensorship.volume_chartSymm_coord1_zero
    (shellTransChart_mem_maximalAtlas 0 hc) hK₀ hK₀_sub
  have h1 := TruthMines.StrongCosmicCensorship.volume_chartSymm_coord1_zero
    (shellTransChart_mem_maximalAtlas 1 hc) hK₁ hK₁_sub
  have hsub : {y ∈ K | rSpatial4 (c.symm y : Vec4) - 2 = 0} ⊆
      {y ∈ K₀ | (c₀.symm y : Vec4) 1 = 0} ∪ {y ∈ K₁ | (c₁.symm y : Vec4) 1 = 0} := by
    intro y ⟨hyK, hy0⟩
    rw [hK_eq] at hyK
    rcases hyK with hy0K | hy1K
    · exact Or.inl ⟨hy0K, by rwa [shellTransChart_symm_coord1 0 c y]⟩
    · exact Or.inr ⟨hy1K, by rwa [shellTransChart_symm_coord1 1 c y]⟩
  exact measure_mono_null hsub (measure_union_null h0 h1)

/-- The singular envelope `y ↦ envWit |rSpatial4 (c.symm y) - 2|` belongs to `L¹(K)` on every
compact `K ⊆ c.target` of every maximal-atlas chart `c` of `MExtWit`. -/
lemma memLp_envWit_comp_chartSymm
    {c : OpenPartialHomeomorph MExtWit Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ MExtWit)
    {K : Set Vec4} (hK : IsCompact K) (hKc : K ⊆ c.target) :
    MemLp (fun y : Vec4 => envWit (|rSpatial4 (c.symm y : Vec4) - 2|))
      (1 : ℝ≥0∞) (volume.restrict K) := by
  let c₀ := (shellChartExtSymm 0).trans c
  let c₁ := (shellChartExtSymm 1).trans c
  obtain ⟨K₀, K₁, hK₀, hK₀_sub, hK₁, hK₁_sub, hK_eq⟩ :=
    exists_compact_union_split hK c₀.open_target c₁.open_target
      (hKc.trans (shellTransChart_target_cover c))
  have h0 := TruthMines.StrongCosmicCensorship.memLp_envelope_comp_chartSymm
    le_rfl δ0Wit_pos measurable_envWit memLp_envWit_one
    (shellTransChart_mem_maximalAtlas 0 hc) hK₀ hK₀_sub
  have h1 := TruthMines.StrongCosmicCensorship.memLp_envelope_comp_chartSymm
    le_rfl δ0Wit_pos measurable_envWit memLp_envWit_one
    (shellTransChart_mem_maximalAtlas 1 hc) hK₁ hK₁_sub
  rw [ENNReal.ofReal_one] at h0 h1
  simp_rw [shellTransChart_symm_coord1] at h0 h1
  have h0' : IntegrableOn (fun y : Vec4 => envWit (|rSpatial4 (c.symm y : Vec4) - 2|)) K₀ volume := by
    unfold IntegrableOn; rw [← memLp_one_iff_integrable]; exact h0
  have h1' : IntegrableOn (fun y : Vec4 => envWit (|rSpatial4 (c.symm y : Vec4) - 2|)) K₁ volume := by
    unfold IntegrableOn; rw [← memLp_one_iff_integrable]; exact h1
  rw [memLp_one_iff_integrable, hK_eq]
  exact h0'.union h1'

/-! ### Smooth Parameterized Ambient Form and Regularized Integration by Parts -/

/-- Smooth parameterization of `formHalfWit w v_eff (basisVec4 α) (basisVec4 β)` in terms of
`(w, (p_val, a_val)) = (w, (psiWit v_eff, aLogWit v_eff))`. -/
def formCoeffSmooth (α β : Fin 4) (q : Vec4 × (ℝ × ℝ)) : ℝ :=
  let w := q.1;
  let p_val := q.2.1;
  let a_val := q.2.2;
  let q_lat := 1 - ((xiSpatial4 w) 2) ^ 2;
  let α_val := q_lat ^ 2 * a_val;
  -2 * Real.exp α_val *
      ((basisVec4 α) 0 * dvCLM4 w (basisVec4 β) + dvCLM4 w (basisVec4 α) * (basisVec4 β) 0) +
    Real.exp (2 * α_val) *
      (Real.cosh (q_lat * p_val) * ⟪vPerpCLM4 w (basisVec4 α), vPerpCLM4 w (basisVec4 β)⟫ +
        p_val * sinhcReal (q_lat * p_val) *
          sigmaBilinS2 (xiSpatial4 w) (vPerpCLM4 w (basisVec4 α)) (vPerpCLM4 w (basisVec4 β)))

lemma formCoeffSmooth_eq_formHalfWit (α β : Fin 4) (w : Vec4) (v_eff : ℝ) :
    formCoeffSmooth α β (w, (psiWit v_eff, aLogWit v_eff)) =
      formHalfWit w v_eff (basisVec4 α) (basisVec4 β) := by
  rw [formHalfWit_apply, bScreenWit_apply]
  dsimp [formCoeffSmooth, omegaSqWit, alphaWit]

lemma contDiffOn_formCoeffSmooth (α β : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (formCoeffSmooth α β) {q : Vec4 × (ℝ × ℝ) | 0 < rSpatial4 q.1} := by
  let U := {q : Vec4 × (ℝ × ℝ) | 0 < rSpatial4 q.1}
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => q.1) U :=
    contDiff_fst.contDiffOn
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => q.2.1) U :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => q.2.2) U :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => rSpatial4 q.1) U :=
    contDiffOn_rSpatial4.comp hw fun _ hq => hq
  have hξ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => xiSpatial4 q.1) U :=
    contDiffOn_xiSpatial4.comp hw fun _ hq => hq
  have hξi : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => (xiSpatial4 q.1) i) U :=
    fun i => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hξ
  have hqlat : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => 1 - ((xiSpatial4 q.1) 2) ^ 2) U :=
    contDiffOn_const.sub ((hξi 2).pow 2)
  have hα_val : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec4 × (ℝ × ℝ) => (1 - ((xiSpatial4 q.1) 2) ^ 2) ^ 2 * q.2.2) U :=
    (hqlat.pow 2).mul ha
  have hdv : ∀ X : Vec4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => dvCLM4 q.1 X) U :=
    fun X => by
      have heq : (fun q : Vec4 × (ℝ × ℝ) => dvCLM4 q.1 X) =
          fun q => ∑ i : Fin 3, (xiSpatial4 q.1) i * (spatialProj4 X) i := by
        funext q; simp [dvCLM4_apply, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
      rw [heq]
      exact ContDiffOn.sum fun i _ => (hξi i).mul contDiffOn_const
  have hvp : ∀ (X : Vec4) (i : Fin 3),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => (vPerpCLM4 q.1 X) i) U :=
    fun X i => by
      have heq : (fun q : Vec4 × (ℝ × ℝ) => (vPerpCLM4 q.1 X) i) =
          fun q => (rSpatial4 q.1)⁻¹ * ((spatialProj4 X) i - dvCLM4 q.1 X * (xiSpatial4 q.1) i) := by
        funext q; simp [vPerpCLM4_apply, dvCLM4_apply]
      rw [heq]
      exact (hr.inv fun _ hq => (ne_of_gt hq)).mul
        (contDiffOn_const.sub ((hdv X).mul (hξi i)))
  have hinner : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec4 × (ℝ × ℝ) => ⟪vPerpCLM4 q.1 (basisVec4 α), vPerpCLM4 q.1 (basisVec4 β)⟫) U := by
    have heq : (fun q : Vec4 × (ℝ × ℝ) =>
        ⟪vPerpCLM4 q.1 (basisVec4 α), vPerpCLM4 q.1 (basisVec4 β)⟫) =
        fun q => ∑ i : Fin 3, (vPerpCLM4 q.1 (basisVec4 α)) i *
          (vPerpCLM4 q.1 (basisVec4 β)) i := by
      funext q; simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact ContDiffOn.sum fun i _ => (hvp _ i).mul (hvp _ i)
  have hwcross : ∀ X : Vec4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec4 × (ℝ × ℝ) => wCrossFunctional (xiSpatial4 q.1) (vPerpCLM4 q.1 X)) U :=
    fun X => by
      have heq : (fun q : Vec4 × (ℝ × ℝ) =>
          wCrossFunctional (xiSpatial4 q.1) (vPerpCLM4 q.1 X)) =
          fun q => -(xiSpatial4 q.1) 1 * (vPerpCLM4 q.1 X) 0 +
            (xiSpatial4 q.1) 0 * (vPerpCLM4 q.1 X) 1 :=
        funext fun q => wCrossFunctional_apply _ _
      rw [heq]
      exact ((hξi 1).neg.mul (hvp X 0)).add ((hξi 0).mul (hvp X 1))
  have hsig : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec4 × (ℝ × ℝ) => sigmaBilinS2 (xiSpatial4 q.1)
        (vPerpCLM4 q.1 (basisVec4 α)) (vPerpCLM4 q.1 (basisVec4 β))) U := by
    have heq : (fun q : Vec4 × (ℝ × ℝ) => sigmaBilinS2 (xiSpatial4 q.1)
        (vPerpCLM4 q.1 (basisVec4 α)) (vPerpCLM4 q.1 (basisVec4 β))) =
        fun q => (vPerpCLM4 q.1 (basisVec4 α)) 2 * (vPerpCLM4 q.1 (basisVec4 β)) 2 -
          wCrossFunctional (xiSpatial4 q.1) (vPerpCLM4 q.1 (basisVec4 α)) *
            wCrossFunctional (xiSpatial4 q.1) (vPerpCLM4 q.1 (basisVec4 β)) :=
      funext fun q => sigmaBilinS2_apply _ _ _
    rw [heq]
    exact ((hvp _ 2).mul (hvp _ 2)).sub ((hwcross _).mul (hwcross _))
  unfold formCoeffSmooth
  exact ((contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn hα_val)).mul
    ((contDiffOn_const.mul (hdv _)).add ((hdv _).mul contDiffOn_const))).add <|
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hα_val)).mul <|
      ((Real.contDiff_cosh.comp_contDiffOn (hqlat.mul hp)).mul hinner).add <|
        ((hp.mul (contDiff_sinhcReal.comp_contDiffOn (hqlat.mul hp))).mul hsig)

/-- Smooth regularization `ρ_ε(s) = -√(s² + ε²)` of `-|s|` for `ε > 0`. -/
private def regNegAbsWit (ε s : ℝ) : ℝ :=
  -Real.sqrt (s ^ 2 + ε ^ 2)

private lemma contDiff_regNegAbsWit {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regNegAbsWit ε) := by
  unfold regNegAbsWit
  refine ContDiff.neg ?_
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact contDiff_iff_contDiffAt.mpr fun s =>
    ContDiffAt.sqrt hpoly.contDiffAt (by positivity)

private lemma hasDerivAt_regNegAbsWit {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (regNegAbsWit ε) (-s / Real.sqrt (s ^ 2 + ε ^ 2)) s := by
  unfold regNegAbsWit
  have hpos : 0 < s ^ 2 + ε ^ 2 := by positivity
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (ε ^ 2)
  have hsq := (hpoly.sqrt hpos.ne').neg
  convert hsq using 1
  have hne : Real.sqrt (s ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma abs_deriv_regNegAbsWit_le_one {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |-s / Real.sqrt (s ^ 2 + ε ^ 2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (s ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

private lemma regNegAbsWit_mem_Ioo {ε s w_open : ℝ} (hε : 0 < ε) (hs : |s| < w_open) :
    regNegAbsWit ε s ∈ Set.Ioo (-(w_open + ε)) 0 := by
  unfold regNegAbsWit
  have hpos : 0 < Real.sqrt (s ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : Real.sqrt (s ^ 2 + ε ^ 2) ≤ |s| + ε := by
    have h1 : 0 ≤ |s| + ε := by positivity
    rw [← Real.sqrt_sq h1]
    refine Real.sqrt_le_sqrt ?_
    have : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [abs_nonneg s, hε]
  exact ⟨by linarith, by linarith⟩

private lemma abs_le_neg_regNegAbsWit (ε s : ℝ) :
    |s| ≤ -regNegAbsWit ε s := by
  unfold regNegAbsWit
  rw [neg_neg, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

private lemma cMetricInChart4_gExtWit_eq
    {c : OpenPartialHomeomorph MExtWit Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ MExtWit)
    {y : Vec4} (hy : y ∈ c.target) (μ ν : Fin 4) :
    cMetricInChart4 gExtWit c y μ ν =
      let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
      let s := rSpatial4 (Ψ y) - 2
      ∑ α : Fin 4, ∑ β : Fin 4,
        formCoeffSmooth α β (Ψ y, (psiWit (-|s|), aLogWit (-|s|))) *
          (pderiv4 μ (fun z => Ψ z α) y * pderiv4 ν (fun z => Ψ z β) y) := by
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  have hΨ_diff : DifferentiableAt ℝ Ψ y :=
    ((TruthMines.StrongCosmicCensorship.openChartSymm_contDiffOn hc).contDiffAt
      (c.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hf_μ := TruthMines.StrongCosmicCensorship.openAtlasField_eq_fderiv hc hy (basisVec4 μ)
  have hf_ν := TruthMines.StrongCosmicCensorship.openAtlasField_eq_fderiv hc hy (basisVec4 ν)
  have hdecomp : ∀ τ : Fin 4,
      fderiv ℝ Ψ y (basisVec4 τ) =
        ∑ α : Fin 4, pderiv4 τ (fun z => Ψ z α) y • basisVec4 α := fun τ => by
    conv_lhs =>
      rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 4) ℝ)
        (fderiv ℝ Ψ y (basisVec4 τ))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    congr 1
    have hc_α := ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp y hΨ_diff.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hc_α (basisVec4 τ)).symm
  change formHalfWit (Ψ y) (-|rSpatial4 (Ψ y) - 2|)
    (show Vec4 from AtlasChart.field c (basisVec4 μ) (c.symm y))
    (show Vec4 from AtlasChart.field c (basisVec4 ν) (c.symm y)) = _
  rw [hf_μ, hf_ν, hdecomp μ, hdecomp ν]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    formCoeffSmooth_eq_formHalfWit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

private lemma norm_basisVec4_le_one (σ : Fin 4) : ‖basisVec4 σ‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  fin_cases σ <;> simp [basisVec4, EuclideanSpace.single]

private lemma contDiffOn_psiWitDeriv1 :
    ContDiffOn ℝ (⊤ : ℕ∞) psiWitDeriv1 (Set.Ioo (-δ0Wit) 0) := by
  have heq : Set.EqOn psiWitDeriv1 (deriv psiWit) (Set.Ioo (-δ0Wit) 0) :=
    fun v hv => ((hasDerivAt_psiWit hv.1 hv.2).deriv).symm
  refine (contDiffOn_psiWit.deriv_of_isOpen isOpen_Ioo (by simp)).congr heq

private lemma contDiffOn_aLogWitDeriv1 :
    ContDiffOn ℝ (⊤ : ℕ∞) aLogWitDeriv1 (Set.Ioo (-δ0Wit) 0) := by
  have heq : Set.EqOn aLogWitDeriv1 (deriv aLogWit) (Set.Ioo (-δ0Wit) 0) :=
    fun v hv => ((hasDerivAt_aLogWit hv.1 hv.2).deriv).symm
  refine (contDiffOn_aLogWit.deriv_of_isOpen isOpen_Ioo (by simp)).congr heq

/-- The even-reflected `C⁰` metric `gExtWit` has distributional weak chart derivatives in `L¹_loc`
across the entire maximal `C^∞` atlas of `MExtWit`. -/
theorem hasWeakChartDerivatives_gExtWit :
    HasWeakChartDerivativesInLpLoc4 (1 : ℝ≥0∞) gExtWit := by
  classical
  intro c hc
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ c.target :=
    TruthMines.StrongCosmicCensorship.openChartSymm_contDiffOn hc
  have hopen_r : IsOpen {w : Vec4 | 0 < rSpatial4 w} :=
    isOpen_lt continuous_const continuous_rSpatial4
  have hΨ_r_pos : ∀ y ∈ c.target, 0 < rSpatial4 (Ψ y) :=
    fun y _ => rSpatial4_pos_of_mem_ext (c.symm y).2
  let s : Vec4 → ℝ := fun z => rSpatial4 (Ψ z) - 2
  have hs_cd : ContDiffOn ℝ (⊤ : ℕ∞) s c.target :=
    (contDiffOn_rSpatial4.comp hΨ_cd fun y hy => hΨ_r_pos y hy).sub contDiffOn_const
  have hΨ_coord_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Ψ z α) c.target :=
    fun α => (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hΨ_cd
  have hpΨ_cd : ∀ τ α : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 τ (fun z => Ψ z α)) c.target := fun τ α => by
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => Ψ z α)) c.target :=
      (hΨ_coord_cd α).fderiv_of_isOpen c.open_target (by simp)
    exact hf.clm_apply contDiffOn_const
  let U_G : Set (Vec4 × (ℝ × ℝ)) := c.target ×ˢ Set.univ
  have hU_G_open : IsOpen U_G := c.open_target.prod isOpen_univ
  let G : Fin 4 → Fin 4 → Vec4 × (ℝ × ℝ) → ℝ := fun μ ν q =>
    ∑ α : Fin 4, ∑ β : Fin 4,
      formCoeffSmooth α β (Ψ q.1, q.2) *
        (pderiv4 μ (fun z => Ψ z α) q.1 * pderiv4 ν (fun z => Ψ z β) q.1)
  have hG_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (G μ ν) U_G := fun μ ν => by
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => (Ψ q.1, q.2)) U_G :=
      (hΨ_cd.comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk contDiff_snd.contDiffOn
    have hfcs : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => formCoeffSmooth α β (Ψ q.1, q.2)) U_G :=
      (contDiffOn_formCoeffSmooth α β).comp hmap fun q hq => hΨ_r_pos q.1 hq.1
    have hj1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => pderiv4 μ (fun z => Ψ z α) q.1) U_G :=
      (hpΨ_cd μ α).comp contDiff_fst.contDiffOn fun q hq => hq.1
    have hj2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 × (ℝ × ℝ) => pderiv4 ν (fun z => Ψ z β) q.1) U_G :=
      (hpΨ_cd ν β).comp contDiff_fst.contDiffOn fun q hq => hq.1
    exact hfcs.mul (hj1.mul hj2)
  let chainD : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ → ℝ → ℝ := fun σ μ ν y v_eff dρ =>
    fderiv ℝ (G μ ν) (y, (psiWit v_eff, aLogWit v_eff))
      (basisVec4 σ, (psiWitDeriv1 v_eff * (dρ * pderiv4 σ s y),
        aLogWitDeriv1 v_eff * (dρ * pderiv4 σ s y)))
  let U_nz : Set Vec4 := {y ∈ c.target | s y ≠ 0}
  have hU_nz_open : IsOpen U_nz :=
    hs_cd.continuousOn.isOpen_inter_preimage c.open_target isOpen_ne
  let D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ := fun σ μ ν =>
    U_nz.indicator fun y => chainD σ μ ν y (-|s y|) (-(s y) / |s y|)
  have hps_cd : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 σ s) c.target := fun σ => by
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ s) c.target :=
      hs_cd.fderiv_of_isOpen c.open_target (by simp)
    exact hf.clm_apply contDiffOn_const
  have hs_abs_lt : ∀ y : Vec4, |s y| < δ0Wit :=
    fun y => abs_r_sub_two_lt_δ0Wit_of_mem_ext (c.symm y).2
  have hD_cont_Unz : ∀ σ μ ν : Fin 4, ContinuousOn (D σ μ ν) U_nz := by
    intro σ μ ν y₀ hy₀
    rcases hy₀ with ⟨hy₀_tgt, hs₀_ne⟩
    have hv₀_mem : -|s y₀| ∈ Set.Ioo (-δ0Wit) 0 :=
      ⟨neg_lt_neg (hs_abs_lt y₀), neg_lt_zero.mpr (abs_pos.mpr hs₀_ne)⟩
    have hs_at : ContinuousAt s y₀ :=
      hs_cd.continuousOn.continuousAt (c.open_target.mem_nhds hy₀_tgt)
    have hv_at : ContinuousAt (fun y => -|s y|) y₀ :=
      continuous_neg.continuousAt.comp (continuous_abs.continuousAt.comp hs_at)
    have hdρ_at : ContinuousAt (fun y => -(s y) / |s y|) y₀ :=
      (continuous_neg.continuousAt.comp hs_at).div
        (continuous_abs.continuousAt.comp hs_at) (abs_ne_zero.mpr hs₀_ne)
    have hψ_at : ContinuousAt (fun y => psiWit (-|s y|)) y₀ :=
      ContinuousAt.comp (g := psiWit)
        (contDiffOn_psiWit.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hv₀_mem)) hv_at
    have ha_at : ContinuousAt (fun y => aLogWit (-|s y|)) y₀ :=
      ContinuousAt.comp (g := aLogWit)
        (contDiffOn_aLogWit.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hv₀_mem)) hv_at
    have hdψ_at : ContinuousAt (fun y => psiWitDeriv1 (-|s y|)) y₀ :=
      ContinuousAt.comp (g := psiWitDeriv1)
        (contDiffOn_psiWitDeriv1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hv₀_mem)) hv_at
    have hda_at : ContinuousAt (fun y => aLogWitDeriv1 (-|s y|)) y₀ :=
      ContinuousAt.comp (g := aLogWitDeriv1)
        (contDiffOn_aLogWitDeriv1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hv₀_mem)) hv_at
    have hps_at : ContinuousAt (pderiv4 σ s) y₀ :=
      (hps_cd σ).continuousOn.continuousAt (c.open_target.mem_nhds hy₀_tgt)
    have hfG_cont : ContinuousOn (fderiv ℝ (G μ ν)) U_G :=
      (hG_cd μ ν).continuousOn_fderiv_of_isOpen hU_G_open (by simp)
    have hfG_at : ContinuousAt
        (fun y => fderiv ℝ (G μ ν) (y, (psiWit (-|s y|), aLogWit (-|s y|)))) y₀ :=
      ContinuousAt.comp (g := fderiv ℝ (G μ ν))
        (hfG_cont.continuousAt (hU_G_open.mem_nhds ⟨hy₀_tgt, trivial⟩))
        (continuousAt_id.prodMk (hψ_at.prodMk ha_at))
    have hdir_at : ContinuousAt (fun y : Vec4 =>
        (basisVec4 σ,
          (psiWitDeriv1 (-|s y|) * ((-(s y) / |s y|) * pderiv4 σ s y),
            aLogWitDeriv1 (-|s y|) * ((-(s y) / |s y|) * pderiv4 σ s y)))) y₀ :=
      continuousAt_const.prodMk
        ((hdψ_at.mul (hdρ_at.mul hps_at)).prodMk (hda_at.mul (hdρ_at.mul hps_at)))
    have hchain_at : ContinuousAt (fun y => chainD σ μ ν y (-|s y|) (-(s y) / |s y|)) y₀ :=
      hfG_at.clm_apply hdir_at
    have hev : D σ μ ν =ᶠ[𝓝 y₀] fun y => chainD σ μ ν y (-|s y|) (-(s y) / |s y|) := by
      filter_upwards [hU_nz_open.mem_nhds ⟨hy₀_tgt, hs₀_ne⟩] with y hy
      exact Set.indicator_of_mem hy _
    exact (hchain_at.congr hev.symm).continuousWithinAt
  -- Unified compact-box bound for `chainD`
  have hchainD_bound : ∀ (K : Set Vec4), IsCompact K → K ⊆ c.target →
      ∀ σ μ ν : Fin 4, ∃ M_C : ℝ, 0 ≤ M_C ∧
        ∀ y ∈ K, ∀ v_eff ∈ Set.Ioo (-δ0Wit) 0, ∀ dρ : ℝ, |dρ| ≤ 1 →
          |chainD σ μ ν y v_eff dρ| ≤ M_C * (1 + envWit (-v_eff)) := by
    intro K hK hKc σ μ ν
    let K_pa : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1
    have hK_prod : IsCompact (K ×ˢ K_pa) := hK.prod (isCompact_Icc.prod isCompact_Icc)
    have hK_prod_sub : K ×ˢ K_pa ⊆ U_G := fun q hq => ⟨hKc hq.1, trivial⟩
    have hfG_cont : ContinuousOn (fderiv ℝ (G μ ν)) (K ×ˢ K_pa) :=
      ((hG_cd μ ν).continuousOn_fderiv_of_isOpen hU_G_open (by simp)).mono hK_prod_sub
    obtain ⟨M_G, hM_G⟩ := hK_prod.exists_bound_of_continuousOn hfG_cont
    obtain ⟨M_s, hM_s⟩ := hK.exists_bound_of_continuousOn ((hps_cd σ).continuousOn.mono hKc)
    let M_C : ℝ := |M_G| * (1 + 2 * |M_s|)
    refine ⟨M_C, by dsimp [M_C]; positivity, fun y hyK v_eff hv dρ hdρ => ?_⟩
    have hpa_mem : (psiWit v_eff, aLogWit v_eff) ∈ K_pa := by
      have hp_bd := psiWit_bounds hv.1 hv.2.le
      have ha_bd := aLogWit_bounds hv.1 hv.2.le
      exact ⟨⟨by linarith, hp_bd.2⟩, ⟨ha_bd.1, by linarith⟩⟩
    have hG_le : ‖fderiv ℝ (G μ ν) (y, (psiWit v_eff, aLogWit v_eff))‖ ≤ |M_G| :=
      (hM_G _ ⟨hyK, hpa_mem⟩).trans (le_abs_self _)
    have hs_le : |pderiv4 σ s y| ≤ |M_s| :=
      (Real.norm_eq_abs _ ▸ hM_s y hyK).trans (le_abs_self _)
    have hE_nn : 0 ≤ envWit (-v_eff) := envWit_nonneg_all _
    have h1_le : |psiWitDeriv1 v_eff * (dρ * pderiv4 σ s y)| ≤ |M_s| * envWit (-v_eff) := by
      rw [abs_mul, abs_mul]
      have hd1 := abs_psiWitDeriv1_le_envWit hv.1 hv.2
      have hd2 : |dρ| * |pderiv4 σ s y| ≤ 1 * |M_s| :=
        mul_le_mul hdρ hs_le (abs_nonneg _) zero_le_one
      calc |psiWitDeriv1 v_eff| * (|dρ| * |pderiv4 σ s y|)
          ≤ envWit (-v_eff) * (1 * |M_s|) :=
            mul_le_mul hd1 hd2 (by positivity) hE_nn
        _ = |M_s| * envWit (-v_eff) := by ring
    have h2_le : |aLogWitDeriv1 v_eff * (dρ * pderiv4 σ s y)| ≤ |M_s| * envWit (-v_eff) := by
      rw [abs_mul, abs_mul]
      have hd1 := abs_aLogWitDeriv1_le_envWit hv.1 hv.2
      have hd2 : |dρ| * |pderiv4 σ s y| ≤ 1 * |M_s| :=
        mul_le_mul hdρ hs_le (abs_nonneg _) zero_le_one
      calc |aLogWitDeriv1 v_eff| * (|dρ| * |pderiv4 σ s y|)
          ≤ envWit (-v_eff) * (1 * |M_s|) :=
            mul_le_mul hd1 hd2 (by positivity) hE_nn
        _ = |M_s| * envWit (-v_eff) := by ring
    have hvec_le : ‖(basisVec4 σ, (psiWitDeriv1 v_eff * (dρ * pderiv4 σ s y),
        aLogWitDeriv1 v_eff * (dρ * pderiv4 σ s y)))‖ ≤
        1 + 2 * |M_s| * envWit (-v_eff) := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs]
      have hb := norm_basisVec4_le_one σ
      have hnonneg : 0 ≤ |M_s| * envWit (-v_eff) := mul_nonneg (abs_nonneg _) hE_nn
      refine max_le (by linarith) ?_
      exact max_le (by linarith) (by linarith)
    calc |chainD σ μ ν y v_eff dρ|
        = ‖chainD σ μ ν y v_eff dρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (G μ ν) (y, (psiWit v_eff, aLogWit v_eff))‖ *
          ‖(basisVec4 σ, (psiWitDeriv1 v_eff * (dρ * pderiv4 σ s y),
            aLogWitDeriv1 v_eff * (dρ * pderiv4 σ s y)))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ |M_G| * (1 + 2 * |M_s| * envWit (-v_eff)) :=
          mul_le_mul hG_le hvec_le (norm_nonneg _) (abs_nonneg _)
      _ ≤ M_C * (1 + envWit (-v_eff)) := by
          dsimp [M_C]
          nlinarith [abs_nonneg M_G, abs_nonneg M_s, hE_nn]
  refine ⟨D, ?_, ?_⟩
  · -- Part 1: `MemLp (D σ μ ν) 1 (volume.restrict K)` for every compact `K ⊆ c.target`
    intro K hK hKc σ μ ν
    let S₀ : Set Vec4 := {y ∈ K | s y = 0}
    have hS₀_comp : IsCompact S₀ := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      have hsK : Continuous (fun y : K => s y.1) :=
        (hs_cd.continuousOn.mono hKc).comp_continuous continuous_subtype_val fun y => y.2
      have hpre : IsCompact ((fun y : K => s y.1) ⁻¹' ({0} : Set ℝ)) :=
        (isClosed_singleton.preimage hsK).isCompact
      convert hpre.image continuous_subtype_val using 1
      ext y; simp [S₀, and_comm]
    have hS₀_meas : MeasurableSet S₀ := hS₀_comp.isClosed.measurableSet
    have hS₀_vol : volume S₀ = 0 := volume_rSpatial4_eq_two_zero hc hK hKc
    let K_nz : Set Vec4 := K \ S₀
    have hK_nz_meas : MeasurableSet K_nz := hK.isClosed.measurableSet.diff hS₀_meas
    have hrestrict_eq : (volume : Measure Vec4).restrict K = volume.restrict K_nz := by
      apply Measure.restrict_congr_set
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun y hy => by
        by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩) hS₀_vol, ?_⟩
      rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
    have hK_nz_sub : K_nz ⊆ U_nz := fun y hy => ⟨hKc hy.1, fun h0 => hy.2 ⟨hy.1, h0⟩⟩
    have haesm : AEStronglyMeasurable (D σ μ ν) (volume.restrict K) := by
      rw [hrestrict_eq]
      exact ((hD_cont_Unz σ μ ν).mono hK_nz_sub).aestronglyMeasurable hK_nz_meas
    obtain ⟨M_C, _, hMC_bd⟩ := hchainD_bound K hK hKc σ μ ν
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨(volume.restrict_apply_univ K).trans_lt hK.measure_lt_top⟩
    have hdom_Lp : MemLp (fun y : Vec4 => M_C * (1 + envWit (|s y|)))
        (1 : ℝ≥0∞) (volume.restrict K) :=
      ((memLp_const (1 : ℝ)).add (memLp_envWit_comp_chartSymm hc hK hKc)).const_mul M_C
    refine hdom_Lp.mono' haesm ?_
    rw [hrestrict_eq]
    filter_upwards [ae_restrict_mem hK_nz_meas] with y hy
    have hyK : y ∈ K := hy.1
    have hs_ne : s y ≠ 0 := fun h0 => hy.2 ⟨hyK, h0⟩
    have hv_mem : -|s y| ∈ Set.Ioo (-δ0Wit) 0 :=
      ⟨neg_lt_neg (hs_abs_lt y), neg_lt_zero.mpr (abs_pos.mpr hs_ne)⟩
    have hdρ_le : abs (-(s y) / abs (s y)) ≤ 1 := by
      rw [abs_div, abs_neg, abs_abs, div_self (abs_ne_zero.mpr hs_ne)]
    have hD_eq : D σ μ ν y = chainD σ μ ν y (-|s y|) (-(s y) / |s y|) := by
      dsimp only [D]
      exact Set.indicator_of_mem (s := U_nz) ⟨hKc hyK, hs_ne⟩ _
    rw [Real.norm_eq_abs, hD_eq]
    simpa only [neg_neg] using hMC_bd y hyK (-|s y|) hv_mem (-(s y) / |s y|) hdρ_le
  · -- Part 2: `ε_n`-regularized integration by parts and dominated convergence
    intro φ hφ_smooth hφ_supp hφ_sub σ μ ν
    let K : Set Vec4 := tsupport φ
    have hK : IsCompact K := hφ_supp
    have hpφ_cont : Continuous (pderiv4 σ φ) :=
      (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hpφ_sub : tsupport (pderiv4 σ φ) ⊆ K := by
      refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
      exact closure_mono fun w hw => by
        rw [Function.mem_support] at hw ⊢
        intro hfd0; apply hw; unfold pderiv4; rw [hfd0]; simp
    have hpφ_supp : HasCompactSupport (pderiv4 σ φ) :=
      hφ_supp.of_isClosed_subset (isClosed_tsupport _) hpφ_sub
    by_cases hKne : K.Nonempty
    · obtain ⟨y_wmax, hy_wmax_K, hy_wmax⟩ :=
        hK.exists_isMaxOn hKne ((continuous_abs.comp_continuousOn hs_cd.continuousOn).mono hφ_sub)
      let w_K : ℝ := |s y_wmax|
      have hw_K_lt : w_K < δ0Wit := hs_abs_lt y_wmax
      let w_open : ℝ := (2 * w_K + δ0Wit) / 3
      let ε_max : ℝ := (δ0Wit - w_K) / 3
      have hw_K_lt_open : w_K < w_open := by dsimp [w_open]; linarith
      have hε_max_pos : 0 < ε_max := by dsimp [ε_max]; linarith
      have hw_sum_lt : w_open + ε_max < δ0Wit := by dsimp [w_open, ε_max]; linarith
      let U_φ : Set Vec4 := {y ∈ c.target | |s y| < w_open}
      have hU_φ_open : IsOpen U_φ :=
        (continuous_abs.comp_continuousOn hs_cd.continuousOn).isOpen_inter_preimage
          c.open_target isOpen_Iio
      have hK_sub_Uφ : K ⊆ U_φ := fun y hy =>
        ⟨hφ_sub hy, lt_of_le_of_lt (hy_wmax hy) hw_K_lt_open⟩
      let ε_seq : ℕ → ℝ := fun n => (ε_max / 2) / ((n : ℝ) + 1)
      have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n => by dsimp [ε_seq]; positivity
      have hε_lt : ∀ n : ℕ, ε_seq n < ε_max := fun n => by
        dsimp [ε_seq]
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [div_le_self (by positivity : 0 ≤ ε_max / 2) h1]
      have hε_tendsto : Tendsto ε_seq atTop (𝓝 0) := by
        simpa [ε_seq, div_eq_mul_inv] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε_max / 2)
      let H_reg : ℕ → Vec4 → ℝ := fun n y =>
        if y ∈ U_φ then
          G μ ν (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
            aLogWit (regNegAbsWit (ε_seq n) (s y))))
        else 0
      have hreg_Ioo : ∀ (n : ℕ) {y : Vec4}, y ∈ U_φ →
          regNegAbsWit (ε_seq n) (s y) ∈ Set.Ioo (-δ0Wit) 0 := fun n {y} hy => by
        have h1 := regNegAbsWit_mem_Ioo (hε_pos n) hy.2
        exact ⟨by linarith [h1.1, hε_lt n, hw_sum_lt], h1.2⟩
      have hH_reg_c1 : ∀ n : ℕ, ContDiffOn ℝ 1 (H_reg n) U_φ := fun n => by
        have hρ_cd : ContDiffOn ℝ 1 (fun y => regNegAbsWit (ε_seq n) (s y)) U_φ :=
          ((contDiff_regNegAbsWit (hε_pos n)).of_le (by simp)).comp_contDiffOn
            ((hs_cd.of_le (by simp)).mono fun y hy => hy.1)
        have hψ_n : ContDiffOn ℝ 1 (fun y => psiWit (regNegAbsWit (ε_seq n) (s y))) U_φ :=
          (contDiffOn_psiWit.of_le (by simp)).comp hρ_cd fun y hy => hreg_Ioo n hy
        have ha_n : ContDiffOn ℝ 1 (fun y => aLogWit (regNegAbsWit (ε_seq n) (s y))) U_φ :=
          (contDiffOn_aLogWit.of_le (by simp)).comp hρ_cd fun y hy => hreg_Ioo n hy
        have harg : ContDiffOn ℝ 1
            (fun y : Vec4 => (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
              aLogWit (regNegAbsWit (ε_seq n) (s y))))) U_φ :=
          contDiffOn_id.prodMk (hψ_n.prodMk ha_n)
        refine (((hG_cd μ ν).of_le (by simp)).comp harg fun y hy => ⟨hy.1, trivial⟩).congr ?_
        intro y hy; simp [H_reg, hy]
      have hibp_n : ∀ n : ℕ,
          (∫ y : Vec4, H_reg n y * pderiv4 σ φ y) =
            -(∫ y : Vec4, pderiv4 σ (H_reg n) y * φ y) :=
        fun n => TruthMines.StrongCosmicCensorship.c1_ibp_on_open
          hU_φ_open (hH_reg_c1 n) hφ_smooth hφ_supp hK_sub_Uφ σ
      have hpH_eq : ∀ (n : ℕ) {y : Vec4}, y ∈ U_φ →
          pderiv4 σ (H_reg n) y =
            chainD σ μ ν y (regNegAbsWit (ε_seq n) (s y))
              (-(s y) / Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2)) := by
        intro n y hy
        have hv_n := hreg_Ioo n hy
        have hs_fd : HasFDerivAt s (fderiv ℝ s y) y :=
          ((hs_cd.contDiffAt (c.open_target.mem_nhds hy.1)).differentiableAt (by simp)).hasFDerivAt
        have hρ_fd := (hasDerivAt_regNegAbsWit (hε_pos n) (s y)).comp_hasFDerivAt y hs_fd
        have hψ_fd := (hasDerivAt_psiWit hv_n.1 hv_n.2).comp_hasFDerivAt y hρ_fd
        have ha_fd := (hasDerivAt_aLogWit hv_n.1 hv_n.2).comp_hasFDerivAt y hρ_fd
        have harg_fd := (hasFDerivAt_id y).prodMk (hψ_fd.prodMk ha_fd)
        have hq_mem : (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
            aLogWit (regNegAbsWit (ε_seq n) (s y)))) ∈ U_G := ⟨hy.1, trivial⟩
        have hG_fd := (((hG_cd μ ν).contDiffAt
          (hU_G_open.mem_nhds hq_mem)).differentiableAt (by simp)).hasFDerivAt
        have hcomp_fd := hG_fd.comp y harg_fd
        have hev : H_reg n =ᶠ[𝓝 y] fun z =>
            G μ ν (z, (psiWit (regNegAbsWit (ε_seq n) (s z)),
              aLogWit (regNegAbsWit (ε_seq n) (s z)))) := by
          filter_upwards [hU_φ_open.mem_nhds hy] with z hz
          simp [H_reg, hz]
        have hfd_H := hcomp_fd.congr_of_eventuallyEq hev
        unfold pderiv4 chainD
        rw [hfd_H.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
        rfl
      -- LHS convergence: `∫ H_reg n * pderiv4 σ φ → ∫ cMetricInChart4 * pderiv4 σ φ`
      have hK_pa : IsCompact (K ×ˢ (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1)) :=
        hK.prod (isCompact_Icc.prod isCompact_Icc)
      obtain ⟨M_G0, hM_G0⟩ := hK_pa.exists_bound_of_continuousOn
        ((hG_cd μ ν).continuousOn.mono fun q hq => ⟨hφ_sub hq.1, trivial⟩)
      have hLHS_tendsto : Tendsto (fun n : ℕ => ∫ y : Vec4, H_reg n y * pderiv4 σ φ y) atTop
          (𝓝 (∫ y : Vec4, cMetricInChart4 gExtWit c y μ ν * pderiv4 σ φ y)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun y => |M_G0| * |pderiv4 σ φ y|) ?_ ?_ ?_ ?_
        · intro n
          have hcont_n : Continuous (fun y => H_reg n y * pderiv4 σ φ y) := by
            rw [continuous_iff_continuousAt]; intro y
            by_cases hy : y ∈ U_φ
            · exact (((hH_reg_c1 n).continuousOn.continuousAt
                (hU_φ_open.mem_nhds hy)).mul hpφ_cont.continuousAt)
            · have hnot : y ∉ tsupport (pderiv4 σ φ) :=
                fun h => hy (hK_sub_Uφ (hpφ_sub h))
              have hev : (fun z => H_reg n z * pderiv4 σ φ z) =ᶠ[𝓝 y] fun _ => 0 := by
                filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot]
                  with z hz
                simp [image_eq_zero_of_notMem_tsupport hz]
              exact continuousAt_const.congr hev.symm
          exact hcont_n.aestronglyMeasurable
        · exact (hpφ_cont.abs.integrable_of_hasCompactSupport hpφ_supp.abs).const_mul |M_G0|
        · intro n
          refine Filter.Eventually.of_forall fun y => ?_
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hyK : y ∈ K
          · have hyU : y ∈ U_φ := hK_sub_Uφ hyK
            have hv_n := hreg_Ioo n hyU
            have hpa : (psiWit (regNegAbsWit (ε_seq n) (s y)),
                aLogWit (regNegAbsWit (ε_seq n) (s y))) ∈
                Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1 :=
              ⟨⟨by linarith [(psiWit_bounds hv_n.1 hv_n.2.le).1],
                (psiWit_bounds hv_n.1 hv_n.2.le).2⟩,
               ⟨(aLogWit_bounds hv_n.1 hv_n.2.le).1,
                by linarith [(aLogWit_bounds hv_n.1 hv_n.2.le).2]⟩⟩
            have hH_eq : H_reg n y = G μ ν (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
                aLogWit (regNegAbsWit (ε_seq n) (s y)))) := by simp [H_reg, hyU]
            rw [hH_eq]
            have hle : |G μ ν (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
                aLogWit (regNegAbsWit (ε_seq n) (s y))))| ≤ |M_G0| :=
              (Real.norm_eq_abs _ ▸ hM_G0 _ ⟨hyK, hpa⟩).trans (le_abs_self _)
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          · have hp0 : pderiv4 σ φ y = 0 :=
              image_eq_zero_of_notMem_tsupport fun h => hyK (hpφ_sub h)
            simp [hp0]
        · refine Filter.Eventually.of_forall fun y => ?_
          by_cases hyK : y ∈ K
          · have hyU : y ∈ U_φ := hK_sub_Uφ hyK
            have hρ_tend : Tendsto (fun n => regNegAbsWit (ε_seq n) (s y)) atTop (𝓝 (-|s y|)) := by
              unfold regNegAbsWit
              have h1 : Tendsto (fun n => (s y) ^ 2 + (ε_seq n) ^ 2) atTop (𝓝 ((s y) ^ 2 + 0 ^ 2)) :=
                tendsto_const_nhds.add (hε_tendsto.pow 2)
              have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).neg
              simpa [Real.sqrt_sq_eq_abs] using h2
            have hv_Ioc : -|s y| ∈ Set.Ioc (-δ0Wit) 0 :=
              ⟨neg_lt_neg (hs_abs_lt y), neg_nonpos.mpr (abs_nonneg _)⟩
            have hρ_mem : ∀ n, regNegAbsWit (ε_seq n) (s y) ∈ Set.Ioc (-δ0Wit) 0 :=
              fun n => ⟨(hreg_Ioo n hyU).1, (hreg_Ioo n hyU).2.le⟩
            have hψ_t : Tendsto (fun n => psiWit (regNegAbsWit (ε_seq n) (s y)))
                atTop (𝓝 (psiWit (-|s y|))) :=
              (continuousOn_psiWit (-|s y|) hv_Ioc).tendsto.comp
                (tendsto_nhdsWithin_iff.mpr ⟨hρ_tend,
                  Filter.Eventually.of_forall hρ_mem⟩)
            have ha_t : Tendsto (fun n => aLogWit (regNegAbsWit (ε_seq n) (s y)))
                atTop (𝓝 (aLogWit (-|s y|))) :=
              (continuousOn_aLogWit (-|s y|) hv_Ioc).tendsto.comp
                (tendsto_nhdsWithin_iff.mpr ⟨hρ_tend,
                  Filter.Eventually.of_forall hρ_mem⟩)
            have hG_at : ContinuousAt (G μ ν) (y, (psiWit (-|s y|), aLogWit (-|s y|))) :=
              (hG_cd μ ν).continuousOn.continuousAt (hU_G_open.mem_nhds ⟨hyU.1, trivial⟩)
            have hH_t : Tendsto (fun n => H_reg n y) atTop
                (𝓝 (cMetricInChart4 gExtWit c y μ ν)) := by
              rw [cMetricInChart4_gExtWit_eq hc hyU.1 μ ν]
              have hfn : (fun n => H_reg n y) = fun n =>
                  G μ ν (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
                    aLogWit (regNegAbsWit (ε_seq n) (s y)))) := by
                funext n; simp [H_reg, hyU]
              rw [hfn]
              exact hG_at.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hψ_t.prodMk_nhds ha_t))
            exact hH_t.mul tendsto_const_nhds
          · have hp0 : pderiv4 σ φ y = 0 :=
              image_eq_zero_of_notMem_tsupport fun h => hyK (hpφ_sub h)
            simp [hp0]
      -- RHS convergence: `∫ pderiv4 σ (H_reg n) * φ → ∫ D σ μ ν * φ`
      obtain ⟨M_C, hMC_nn, hMC_bd⟩ := hchainD_bound K hK hφ_sub σ μ ν
      obtain ⟨M_φ, hM_φ⟩ := hK.exists_bound_of_continuousOn hφ_smooth.continuous.continuousOn
      let S₀ : Set Vec4 := {y ∈ K | s y = 0}
      have hS₀_vol : volume S₀ = 0 := volume_rSpatial4_eq_two_zero hc hK hφ_sub
      let B_dom : Vec4 → ℝ := K.indicator fun y => M_C * |M_φ| * (1 + envWit (|s y|))
      have hRHS_tendsto : Tendsto (fun n : ℕ => ∫ y : Vec4, pderiv4 σ (H_reg n) y * φ y) atTop
          (𝓝 (∫ y : Vec4, D σ μ ν y * φ y)) := by
        refine tendsto_integral_of_dominated_convergence B_dom ?_ ?_ ?_ ?_
        · intro n
          have hcont_n : Continuous (fun y => pderiv4 σ (H_reg n) y * φ y) := by
            rw [continuous_iff_continuousAt]; intro y
            by_cases hy : y ∈ U_φ
            · have hp_cont : ContinuousOn (pderiv4 σ (H_reg n)) U_φ :=
                (((hH_reg_c1 n).continuousOn_fderiv_of_isOpen hU_φ_open le_rfl).clm_apply
                  continuousOn_const)
              exact (hp_cont.continuousAt (hU_φ_open.mem_nhds hy)).mul
                hφ_smooth.continuous.continuousAt
            · have hnot : y ∉ K := fun h => hy (hK_sub_Uφ h)
              have hev : (fun z => pderiv4 σ (H_reg n) z * φ z) =ᶠ[𝓝 y] fun _ => 0 := by
                filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnot]
                  with z hz
                simp [image_eq_zero_of_notMem_tsupport hz]
              exact continuousAt_const.congr hev.symm
          exact hcont_n.aestronglyMeasurable
        · have : IsFiniteMeasure (volume.restrict K) :=
            ⟨(volume.restrict_apply_univ K).trans_lt hK.measure_lt_top⟩
          have hLp : MemLp (fun y : Vec4 => M_C * |M_φ| * (1 + envWit (|s y|)))
              (1 : ℝ≥0∞) (volume.restrict K) :=
            ((memLp_const (1 : ℝ)).add (memLp_envWit_comp_chartSymm hc hK hφ_sub)).const_mul
              (M_C * |M_φ|)
          rw [integrable_indicator_iff hK.isClosed.measurableSet]
          exact memLp_one_iff_integrable.mp hLp
        · intro n
          have hae_S₀ : ∀ᵐ y ∂volume, y ∉ S₀ :=
            compl_mem_ae_iff.mpr hS₀_vol
          filter_upwards [hae_S₀] with y hy_notS₀
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hyK : y ∈ K
          · have hs_ne : s y ≠ 0 := fun h0 => hy_notS₀ ⟨hyK, h0⟩
            have hyU : y ∈ U_φ := hK_sub_Uφ hyK
            have hv_n := hreg_Ioo n hyU
            dsimp only [B_dom]
            rw [hpH_eq n hyU, Set.indicator_of_mem hyK]
            have h1 := hMC_bd y hyK _ hv_n _ (abs_deriv_regNegAbsWit_le_one (hε_pos n) (s y))
            have hφ_le : |φ y| ≤ |M_φ| :=
              (Real.norm_eq_abs _ ▸ hM_φ y hyK).trans (le_abs_self _)
            have hanti : envWit (-regNegAbsWit (ε_seq n) (s y)) ≤ envWit (|s y|) :=
              antitoneOn_envWit
                ⟨abs_pos.mpr hs_ne, hs_abs_lt y⟩
                ⟨neg_pos.mpr hv_n.2, neg_lt.mp hv_n.1⟩
                (abs_le_neg_regNegAbsWit (ε_seq n) (s y))
            have hE_nn : 0 ≤ envWit (-regNegAbsWit (ε_seq n) (s y)) := envWit_nonneg_all _
            calc |chainD σ μ ν y (regNegAbsWit (ε_seq n) (s y))
                    (-(s y) / Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2))| * |φ y|
                ≤ (M_C * (1 + envWit (-regNegAbsWit (ε_seq n) (s y)))) * |M_φ| :=
                  mul_le_mul h1 hφ_le (abs_nonneg _) (by positivity)
              _ ≤ M_C * |M_φ| * (1 + envWit (|s y|)) := by
                  have hMM : 0 ≤ M_C * |M_φ| := mul_nonneg hMC_nn (abs_nonneg M_φ); nlinarith [hMM, hanti]
          · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
            simp [B_dom, Set.indicator_of_notMem hyK, hφ0]
        · have hae_S₀ : ∀ᵐ y ∂volume, y ∉ S₀ :=
            compl_mem_ae_iff.mpr hS₀_vol
          filter_upwards [hae_S₀] with y hy_notS₀
          by_cases hyK : y ∈ K
          · have hs_ne : s y ≠ 0 := fun h0 => hy_notS₀ ⟨hyK, h0⟩
            have hyU : y ∈ U_φ := hK_sub_Uφ hyK
            have hv_mem : -|s y| ∈ Set.Ioo (-δ0Wit) 0 :=
              ⟨neg_lt_neg (hs_abs_lt y), neg_lt_zero.mpr (abs_pos.mpr hs_ne)⟩
            have hsq_t : Tendsto (fun n => Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2))
                atTop (𝓝 (|s y|)) := by
              have h1 : Tendsto (fun n => (s y) ^ 2 + (ε_seq n) ^ 2) atTop (𝓝 ((s y) ^ 2 + 0 ^ 2)) :=
                tendsto_const_nhds.add (hε_tendsto.pow 2)
              simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
            have hρ_t : Tendsto (fun n => regNegAbsWit (ε_seq n) (s y)) atTop (𝓝 (-|s y|)) :=
              hsq_t.neg
            have hdρ_t : Tendsto
                (fun n => -(s y) / Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2))
                atTop (𝓝 (-(s y) / |s y|)) :=
              tendsto_const_nhds.div hsq_t (abs_ne_zero.mpr hs_ne)
            have hψ_t : Tendsto (fun n => psiWit (regNegAbsWit (ε_seq n) (s y)))
                atTop (𝓝 (psiWit (-|s y|))) :=
              (contDiffOn_psiWit.continuousOn.continuousAt
                (isOpen_Ioo.mem_nhds hv_mem)).tendsto.comp hρ_t
            have ha_t : Tendsto (fun n => aLogWit (regNegAbsWit (ε_seq n) (s y)))
                atTop (𝓝 (aLogWit (-|s y|))) :=
              (contDiffOn_aLogWit.continuousOn.continuousAt
                (isOpen_Ioo.mem_nhds hv_mem)).tendsto.comp hρ_t
            have hdψ_t : Tendsto (fun n => psiWitDeriv1 (regNegAbsWit (ε_seq n) (s y)))
                atTop (𝓝 (psiWitDeriv1 (-|s y|))) :=
              (contDiffOn_psiWitDeriv1.continuousOn.continuousAt
                (isOpen_Ioo.mem_nhds hv_mem)).tendsto.comp hρ_t
            have hda_t : Tendsto (fun n => aLogWitDeriv1 (regNegAbsWit (ε_seq n) (s y)))
                atTop (𝓝 (aLogWitDeriv1 (-|s y|))) :=
              (contDiffOn_aLogWitDeriv1.continuousOn.continuousAt
                (isOpen_Ioo.mem_nhds hv_mem)).tendsto.comp hρ_t
            have hfG_at : ContinuousAt (fderiv ℝ (G μ ν))
                (y, (psiWit (-|s y|), aLogWit (-|s y|))) :=
              ((hG_cd μ ν).continuousOn_fderiv_of_isOpen hU_G_open (by simp)).continuousAt
                (hU_G_open.mem_nhds ⟨hyU.1, trivial⟩)
            have hfG_t : Tendsto
                (fun n => fderiv ℝ (G μ ν) (y, (psiWit (regNegAbsWit (ε_seq n) (s y)),
                  aLogWit (regNegAbsWit (ε_seq n) (s y)))))
                atTop (𝓝 (fderiv ℝ (G μ ν) (y, (psiWit (-|s y|), aLogWit (-|s y|))))) :=
              hfG_at.tendsto.comp
                ((tendsto_const_nhds (x := y)).prodMk_nhds (hψ_t.prodMk_nhds ha_t))
            have hdir_t : Tendsto
                (fun n => (basisVec4 σ,
                  (psiWitDeriv1 (regNegAbsWit (ε_seq n) (s y)) *
                    ((-(s y) / Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2)) * pderiv4 σ s y),
                   aLogWitDeriv1 (regNegAbsWit (ε_seq n) (s y)) *
                    ((-(s y) / Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2)) * pderiv4 σ s y))))
                atTop (𝓝 (basisVec4 σ,
                  (psiWitDeriv1 (-|s y|) * ((-(s y) / |s y|) * pderiv4 σ s y),
                   aLogWitDeriv1 (-|s y|) * ((-(s y) / |s y|) * pderiv4 σ s y)))) :=
              (tendsto_const_nhds (x := basisVec4 σ)).prodMk_nhds
                ((hdψ_t.mul (hdρ_t.mul (tendsto_const_nhds (x := pderiv4 σ s y)))).prodMk_nhds
                  (hda_t.mul (hdρ_t.mul (tendsto_const_nhds (x := pderiv4 σ s y)))))
            have hchain_t : Tendsto (fun n => pderiv4 σ (H_reg n) y) atTop
                (𝓝 (D σ μ ν y)) := by
              have hfn : (fun n => pderiv4 σ (H_reg n) y) = fun n =>
                  chainD σ μ ν y (regNegAbsWit (ε_seq n) (s y))
                    (-(s y) / Real.sqrt ((s y) ^ 2 + (ε_seq n) ^ 2)) :=
                funext fun n => hpH_eq n hyU
              have hDeq : D σ μ ν y = chainD σ μ ν y (-|s y|) (-(s y) / |s y|) := by
                dsimp only [D]
                exact Set.indicator_of_mem (s := U_nz) ⟨hyU.1, hs_ne⟩ _
              rw [hfn, hDeq]
              exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp
                (hfG_t.prodMk_nhds hdir_t)
            exact hchain_t.mul tendsto_const_nhds
          · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
            simp [hφ0]
      have hlim_eq : Tendsto (fun n : ℕ => ∫ y : Vec4, H_reg n y * pderiv4 σ φ y) atTop
          (𝓝 (-(∫ y : Vec4, D σ μ ν y * φ y))) := by
        simpa only [hibp_n] using hRHS_tendsto.neg
      exact tendsto_nhds_unique hLHS_tendsto hlim_eq
    · -- Degenerate `tsupport φ = ∅` case: `φ = 0` everywhere
      have hK_emp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      have hφ0 : ∀ y : Vec4, φ y = 0 := fun y =>
        image_eq_zero_of_notMem_tsupport (by simp [K, hK_emp])
      have hpφ0 : ∀ y : Vec4, fderiv ℝ φ y (basisVec4 σ) = 0 := fun y => by
        have heq : φ = fun _ => (0 : ℝ) := funext hφ0
        rw [heq]; simp
      simp [hφ0, hpφ0]

/-- The even-reflected witness extension `(MExtWit, gExtWit, ιWit)` is a proper `C⁰ ∩ W^{1,1}_loc`
Lorentzian extension of `(MWit, gWit)`. -/
theorem isProperC0W11_gExtWit :
    IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) gWit gExtWit ιWit where
  toProperC0 := isProperC0Extension_gExtWit
  weak_w1p := hasWeakChartDerivatives_gExtWit

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility

