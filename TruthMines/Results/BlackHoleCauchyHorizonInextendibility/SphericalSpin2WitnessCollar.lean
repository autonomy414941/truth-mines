module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.CollarTidalBridge
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2WitnessWeakDeriv

/-!
# Part 3D-1: Collar Geometry and Principal-Frame Tidal Curvature of the Spin-`2` Witness

Constructs the collar parameterization `ΦWit : ℝ → ℝ → S2Wit → MWit` of `(MWit, gWit, TWit)`,
verifies the double-null metric relations (`hmetric_ΦWit`), and evaluates the screen tidal
Riemann curvature components `R(E₄, ·, E₄, ·)` on `(MWit, gWit, cLCWit)` via
`CollarShearBridge.tidal_riccati_component4` in the `SO(2)`-adapted principal orthonormal screen
frame `(E_θ, E_φ)`. In particular:
- the Raychaudhuri trace `R₁₁ + R₂₂ = 0` vanishes identically across all of `S2Wit` (including
  both poles);
- on any `γ`-orthonormal chart Gram–Schmidt basis `(E₁, E₂)`, `O(2)` frame invariance yields the
  exact modulus `‖psi_tf‖ = |α_pr(v, ξ)|` away from the poles, as well as the global pole-free
  chart representation of `R₁₁`, `R₂₂`, and `R₁₂`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.NullOptics (
  scalarRate4 SmoothTangentFieldOn4 MDiffTangentFieldAt4 tidal_riccati_component4)

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 spatialProj4_joinTimeSpatial4)

open MeasureTheory Filter Topology Set Bundle Function
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### 1. Collar Parameterization `ΦWit`, Coordinates, and Double-Null Metric Identities -/

def collarUVDomWit : Set Vec2 :=
  {uv : Vec2 | uv 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ uv 1 ∈ Set.Ioo (-δ0Wit) 0}

lemma isOpen_collarUVDomWit : IsOpen collarUVDomWit := by
  have h0 : Continuous (fun uv : Vec2 => uv 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous
  have h1 : Continuous (fun uv : Vec2 => uv 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

lemma joinTimeSpatial4_eq_basis (t : ℝ) (w : Vec3) :
    joinTimeSpatial4 t w =
      t • basisVec4 0 + (w 0) • basisVec4 1 + (w 1) • basisVec4 2 + (w 2) • basisVec4 3 := by
  have h0 := joinTimeSpatial4_zero_coord t w
  have hsp := spatialProj4_joinTimeSpatial4 t w
  have h1 := congrArg (fun z : Vec3 => z 0) hsp
  have h2 := congrArg (fun z : Vec3 => z 1) hsp
  have h3 := congrArg (fun z : Vec3 => z 2) hsp
  simp only [spatialProj4] at h1 h2 h3
  ext μ; fin_cases μ <;> simp [basisVec4] <;> assumption

def ΦWitVec (u v : ℝ) (ϑ : S2Wit) : Vec4 :=
  joinTimeSpatial4 u ((2 + v) • iotaS2Wit ϑ)

lemma rSpatial4_ΦWitVec (u : ℝ) {v : ℝ} (hv : -δ0Wit < v) (ϑ : S2Wit) :
    rSpatial4 (ΦWitVec u v ϑ) = 2 + v := by
  have h2v : 0 < 2 + v := by linarith [one_lt_two_sub_δ0Wit]
  rw [rSpatial4_eq_norm, ΦWitVec, spatialProj4_joinTimeSpatial4,
    norm_smul, Real.norm_of_nonneg h2v.le, (show ‖iotaS2Wit ϑ‖ = 1 from mem_sphere_zero_iff_norm.mp ϑ.2), mul_one]

lemma xiSpatial4_ΦWitVec (u : ℝ) {v : ℝ} (hv : -δ0Wit < v) (ϑ : S2Wit) :
    xiSpatial4 (ΦWitVec u v ϑ) = iotaS2Wit ϑ := by
  have h2v : 0 < 2 + v := by linarith [one_lt_two_sub_δ0Wit]
  unfold xiSpatial4
  rw [rSpatial4_ΦWitVec u hv ϑ, ΦWitVec, spatialProj4_joinTimeSpatial4,
    inv_smul_smul₀ h2v.ne']

lemma ΦWitVec_mem_M {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-δ0Wit) 0) (ϑ : S2Wit) :
    ΦWitVec u v ϑ ∈ (shellOpenM : Set Vec4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [ΦWitVec, joinTimeSpatial4_zero_coord] using hu.1
  · simpa [ΦWitVec, joinTimeSpatial4_zero_coord] using hu.2
  · rw [rSpatial4_ΦWitVec u hv.1 ϑ]; linarith [hv.1]
  · rw [rSpatial4_ΦWitVec u hv.1 ϑ]; linarith [hv.2]

def fallbackPointMWit : MWit :=
  ⟨joinTimeSpatial4 0 ((2 - δ0Wit / 2) • EuclideanSpace.single 0 (1 : ℝ)), by
    have hδ : 0 < δ0Wit := δ0Wit_pos
    have hpos : 0 < 2 - δ0Wit / 2 := by linarith [one_lt_two_sub_δ0Wit]
    have hr : rSpatial4 (joinTimeSpatial4 0
        ((2 - δ0Wit / 2) • (EuclideanSpace.single 0 (1 : ℝ) : Vec3))) = 2 - δ0Wit / 2 := by
      rw [rSpatial4_eq_norm, spatialProj4_joinTimeSpatial4, norm_smul,
        Real.norm_of_nonneg hpos.le, norm_e0_vec3, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · rw [hr]; linarith
    · rw [hr]; linarith⟩

def ΦWit (u v : ℝ) (ϑ : S2Wit) : MWit :=
  if h : u ∈ Set.Ioo (-1 : ℝ) 1 ∧ v ∈ Set.Ioo (-δ0Wit) 0 then
    ⟨ΦWitVec u v ϑ, ΦWitVec_mem_M h.1 h.2 ϑ⟩
  else fallbackPointMWit

lemma ΦWit_val_of_mem {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-δ0Wit) 0) (ϑ : S2Wit) :
    (ΦWit u v ϑ : Vec4) = ΦWitVec u v ϑ := by
  have h : u ∈ Set.Ioo (-1 : ℝ) 1 ∧ v ∈ Set.Ioo (-δ0Wit) 0 := ⟨hu, hv⟩
  simp [ΦWit, h]

def uCoordWit (x : MWit) : ℝ := (x : Vec4) 0
def vCoordWit (x : MWit) : ℝ := rSpatial4 (x : Vec4) - 2
def ϑCoordWit (x : MWit) : S2Wit := thetaSpatialExt (ιWit x)
def ΩSqCollarWit (_ v : ℝ) (ϑ : S2Wit) : ℝ := omegaSqWit v (iotaS2Wit ϑ)
def bvCollarWit (_ _ : ℝ) (ϑ : S2Wit) : TangentSpace I₂ ϑ := 0
def γScreenWit (_ v : ℝ) (ϑ : S2Wit) :
    TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ :=
  (bScreenWit v (iotaS2Wit ϑ)).bilinearComp (dIotaS2Wit ϑ) (dIotaS2Wit ϑ)
def flowBvWit (_ _ _ : ℝ) (ϑ : S2Wit) : S2Wit := ϑ

private lemma contMDiffAt_opens_of_val_M {P : Type*} [TopologicalSpace P]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP P] {g : P → MWit} {p₀ : P}
    (hg : ContMDiffAt IP I₄ ∞ (fun p : P => (g p : Vec4)) p₀) :
    ContMDiffAt IP I₄ ∞ g p₀ := by
  let y₀ : MWit := g p₀
  have hy_tgt : (y₀ : Vec4) ∈ (chartAt Vec4 y₀).target :=
    (chartAt Vec4 y₀).map_source (mem_chart_source Vec4 y₀)
  have hsymm : ContMDiffAt I₄ I₄ ∞ (chartAt Vec4 y₀).symm (y₀ : Vec4) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y₀) hy_tgt
  have hcomp : ContMDiffAt IP I₄ ∞ ((chartAt Vec4 y₀).symm ∘ fun p => (g p : Vec4)) p₀ :=
    hsymm.comp p₀ hg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((chartAt Vec4 y₀).open_target.mem_nhds hy_tgt)] with p hp
  exact Subtype.ext ((chartAt Vec4 y₀).right_inv hp).symm

lemma hΦ_smooth_ΦWit :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) I₄ ∞
      (fun p : Vec2 × S2Wit => ΦWit (p.1 0) (p.1 1) p.2)
      (collarUVDomWit ×ˢ Set.univ) := by
  intro p₀ hp₀
  apply (contMDiffAt_opens_of_val_M ?_).contMDiffWithinAt
  have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
    isOpen_collarUVDomWit.prod isOpen_univ
  have hu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => p.1 0) p₀ :=
    ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => 2 + p.1 1) p₀ :=
    contMDiffAt_const.add
      (((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
        contMDiff_fst).contMDiffAt)
  have hiota : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec3) ∞
      (fun p : Vec2 × S2Wit => iotaS2Wit p.2) p₀ :=
    (contMDiff_iotaS2Wit.comp contMDiff_snd).contMDiffAt
  have hsp : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec3) ∞
      (fun p : Vec2 × S2Wit => (2 + p.1 1) • iotaS2Wit p.2) p₀ := hv.smul hiota
  have hsp_k : ∀ k : Fin 3, ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => ((2 + p.1 1) • iotaS2Wit p.2) k) p₀ := fun k =>
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp p₀ hsp
  have hvec : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) I₄ ∞
      (fun p : Vec2 × S2Wit =>
        (p.1 0) • basisVec4 0 + (((2 + p.1 1) • iotaS2Wit p.2) 0) • basisVec4 1 +
          (((2 + p.1 1) • iotaS2Wit p.2) 1) • basisVec4 2 +
          (((2 + p.1 1) • iotaS2Wit p.2) 2) • basisVec4 3) p₀ :=
    (((hu.smul contMDiffAt_const).add ((hsp_k 0).smul contMDiffAt_const)).add
      ((hsp_k 1).smul contMDiffAt_const)).add ((hsp_k 2).smul contMDiffAt_const)
  refine hvec.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hp₀] with p hp
  rw [ΦWit_val_of_mem hp.1.1 hp.1.2 p.2, ΦWitVec, joinTimeSpatial4_eq_basis]

lemma hu_smooth_ΦWit : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ uCoordWit Set.univ :=
  ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).contDiff.contMDiff.comp
    (contMDiff_val_opens shellOpenM)).contMDiffOn

lemma hv_smooth_ΦWit : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ vCoordWit Set.univ := by
  intro x _
  have hopen_r : IsOpen {w : Vec4 | 0 < rSpatial4 w} :=
    isOpen_lt continuous_const continuous_rSpatial4
  have hr : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun y : MWit => rSpatial4 (y : Vec4)) x :=
    ((contDiffOn_rSpatial4.contDiffAt
      (hopen_r.mem_nhds (rSpatial4_pos_of_mem_M x.2))).contMDiffAt).comp x
      (contMDiff_val_opens shellOpenM x)
  exact (hr.sub contMDiffAt_const).contMDiffWithinAt

lemma hϑ_smooth_ΦWit : ContMDiffOn I₄ I₂ ∞ ϑCoordWit Set.univ :=
  (contMDiff_thetaSpatialExt.comp contMDiff_ιWit).contMDiffOn

lemma hΦ_left_inv_ΦWit :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ v ∈ Set.Ioo (-δ0Wit) 0, ∀ ϑ : S2Wit,
      let q := ΦWit u v ϑ
      uCoordWit q = u ∧ vCoordWit q = v ∧ ϑCoordWit q = ϑ := by
  intro u hu v hv ϑ
  have hval := ΦWit_val_of_mem hu hv ϑ
  refine ⟨?_, ?_, ?_⟩
  · simp [uCoordWit, hval, ΦWitVec]
  · simp [vCoordWit, hval, rSpatial4_ΦWitVec u hv.1 ϑ]
  · apply Subtype.ext
    change xiSpatial4 (ΦWit u v ϑ : Vec4) = (ϑ : Vec3)
    rw [hval, xiSpatial4_ΦWitVec u hv.1 ϑ]
    rfl

lemma hΦ_right_inv_ΦWit :
    ∀ q ∈ (Set.univ : Set MWit),
      uCoordWit q ∈ Set.Ioo (-1 : ℝ) 1 ∧ vCoordWit q ∈ Set.Ioo (-δ0Wit) 0 ∧
        ΦWit (uCoordWit q) (vCoordWit q) (ϑCoordWit q) = q := by
  intro q _
  have hu : uCoordWit q ∈ Set.Ioo (-1 : ℝ) 1 := ⟨q.2.1, q.2.2.1⟩
  have hv : vCoordWit q ∈ Set.Ioo (-δ0Wit) 0 :=
    ⟨by unfold vCoordWit; linarith [q.2.2.2.1], by unfold vCoordWit; linarith [q.2.2.2.2]⟩
  refine ⟨hu, hv, Subtype.ext ?_⟩
  rw [ΦWit_val_of_mem hu hv (ϑCoordWit q)]
  unfold ΦWitVec uCoordWit vCoordWit ϑCoordWit thetaSpatialExt iotaS2Wit
  have hr : 0 < rSpatial4 (q : Vec4) := rSpatial4_pos_of_mem_M q.2
  have h2v : 2 + (rSpatial4 (q : Vec4) - 2) = rSpatial4 (q : Vec4) := by ring
  change joinTimeSpatial4 ((q : Vec4) 0)
    ((2 + (rSpatial4 (q : Vec4) - 2)) • ((rSpatial4 (q : Vec4))⁻¹ • spatialProj4 (q : Vec4))) =
    (q : Vec4)
  rw [h2v, smul_inv_smul₀ hr.ne', joinTimeSpatial4_eta]

lemma hΩ_pos_ΦWit :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ v ∈ Set.Ioo (-δ0Wit) 0, ∀ ϑ : S2Wit,
      0 < ΩSqCollarWit u v ϑ := by
  intro _ _ v hv ϑ
  exact lt_of_lt_of_le zero_lt_one (omegaSqWit_bounds hv.1 hv.2.le ϑ.2).1

lemma hΩ_smooth_ΦWit :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => ΩSqCollarWit (p.1 0) (p.1 1) p.2)
      (collarUVDomWit ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
    isOpen_collarUVDomWit.prod isOpen_univ
  have hv_mem : p₀.1 1 ∈ Set.Ioo (-δ0Wit) 0 := hp₀.1.2
  have hv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => p.1 1) p₀ :=
    (((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt)
  have ha : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => aLogWit (p.1 1)) p₀ :=
    ((contDiffOn_aLogWit.contDiffAt (isOpen_Ioo.mem_nhds hv_mem)).contMDiffAt).comp p₀ hv
  have hξ2 : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => (iotaS2Wit p.2) 2) p₀ :=
    ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.comp
      (contMDiff_iotaS2Wit.comp contMDiff_snd)).contMDiffAt
  have hqlat : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => (1 - ((iotaS2Wit p.2) 2) ^ 2) ^ 2) p₀ :=
    ((contMDiffAt_const (c := (1 : ℝ))).sub (hξ2.pow 2)).pow 2
  have hexp : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => Real.exp ((1 - ((iotaS2Wit p.2) 2) ^ 2) ^ 2 * aLogWit (p.1 1))) p₀ :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp p₀ (hqlat.mul ha)
  exact (hexp.congr_of_eventuallyEq (by
    filter_upwards [hopen.mem_nhds hp₀] with p _
    simp [ΩSqCollarWit, omegaSqWit, alphaWit, sq])).contMDiffWithinAt

lemma hb_v_smooth_ΦWit :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞
      (fun p : Vec2 × S2Wit =>
        TotalSpace.mk' (E := TangentSpace I₂) Vec2 p.2 (bvCollarWit (p.1 0) (p.1 1) p.2))
      (collarUVDomWit ×ˢ Set.univ) := by
  intro p₀ _
  let sec : Vec2 × S2Wit → TotalSpace Vec2 (TangentSpace I₂ : S2Wit → Type _) :=
    fun p => TotalSpace.mk' (E := TangentSpace I₂) Vec2 p.2 0
  refine ((contMDiffAt_totalSpace (f := sec) (x₀ := p₀)).mpr
    ⟨contMDiff_snd.contMDiffAt, ?_⟩).contMDiffWithinAt
  have h0 : (fun p : Vec2 × S2Wit =>
      (trivializationAt Vec2 (TangentSpace I₂) p₀.2 (sec p)).2) =ᶠ[𝓝 p₀] fun _ => (0 : Vec2) := by
    have hbase : IsOpen (trivializationAt Vec2 (TangentSpace I₂) p₀.2).baseSet :=
      (trivializationAt Vec2 (TangentSpace I₂) p₀.2).open_baseSet
    have hmem : p₀.2 ∈ (trivializationAt Vec2 (TangentSpace I₂) p₀.2).baseSet :=
      mem_baseSet_trivializationAt Vec2 (TangentSpace I₂) p₀.2
    filter_upwards [(hbase.preimage continuous_snd).mem_nhds hmem] with p hp
    exact ((trivializationAt Vec2 (TangentSpace I₂) p₀.2).linear ℝ hp).map_zero
  exact contMDiffAt_const.congr_of_eventuallyEq h0

lemma hγ_symm_ΦWit (u v : ℝ) (ϑ : S2Wit) (w₁ w₂ : TangentSpace I₂ ϑ) :
    γScreenWit u v ϑ w₁ w₂ = γScreenWit u v ϑ w₂ w₁ := by
  dsimp [γScreenWit]
  exact bScreenWit_symm v (iotaS2Wit ϑ) (dIotaS2Wit ϑ w₁) (dIotaS2Wit ϑ w₂)

lemma hγ_pos_ΦWit :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ v ∈ Set.Ioo (-δ0Wit) 0, ∀ ϑ : S2Wit,
      ∀ w : TangentSpace I₂ ϑ, w ≠ 0 → 0 < γScreenWit u v ϑ w w := by
  intro _ _ v hv ϑ w hw
  have hne : dIotaS2Wit ϑ w ≠ 0 := fun h0 =>
    hw (injective_dIotaS2Wit ϑ (h0.trans (map_zero (dIotaS2Wit ϑ)).symm))
  have hnorm_pos : 0 < ‖dIotaS2Wit ϑ w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hlo := (bScreenWit_quad_bounds hv.1 hv.2.le ϑ.2 (inner_iotaS2Wit_dIotaS2Wit_self ϑ w)).1
  change 0 < bScreenWit v (iotaS2Wit ϑ) (dIotaS2Wit ϑ w) (dIotaS2Wit ϑ w)
  dsimp [iotaS2Wit] at hlo ⊢
  linarith

lemma hγ_smooth_ΦWit :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)) ∞
      (fun p : Vec2 × S2Wit =>
        TotalSpace.mk'
          (E := fun ϑ : S2Wit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ)
          (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) p.2 (γScreenWit (p.1 0) (p.1 1) p.2))
      (collarUVDomWit ×ˢ Set.univ) := by
  have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
    isOpen_collarUVDomWit.prod isOpen_univ
  refine contMDiffOn_pullbackBilinS2 hopen contMDiff_snd.contMDiffOn fun X₁ X₂ p₀ hp₀ => ?_
  have hv_mem : p₀.1 1 ∈ Set.Ioo (-δ0Wit) 0 := hp₀.1.2
  have hv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => p.1 1) p₀ :=
    (((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt)
  have hp_at : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => psiWit (p.1 1)) p₀ :=
    ((contDiffOn_psiWit.contDiffAt (isOpen_Ioo.mem_nhds hv_mem)).contMDiffAt).comp p₀ hv
  have ha_at : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞ (fun p : Vec2 × S2Wit => aLogWit (p.1 1)) p₀ :=
    ((contDiffOn_aLogWit.contDiffAt (isOpen_Ioo.mem_nhds hv_mem)).contMDiffAt).comp p₀ hv
  have hξ : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec3) ∞
      (fun p : Vec2 × S2Wit => iotaS2Wit p.2) p₀ :=
    (contMDiff_iotaS2Wit.comp contMDiff_snd).contMDiffAt
  have hξi : ∀ k : Fin 3, ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => (iotaS2Wit p.2) k) p₀ :=
    fun k => ((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp p₀ hξ
  have hq : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => 1 - ((iotaS2Wit p.2) 2) ^ 2) p₀ :=
    (contMDiffAt_const (c := (1 : ℝ))).sub ((hξi 2).pow 2)
  have h2α : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => Real.exp (2 * ((1 - ((iotaS2Wit p.2) 2) ^ 2) ^ 2 * aLogWit (p.1 1)))) p₀ :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp p₀
      ((contMDiffAt_const (c := (2 : ℝ))).mul ((hq.pow 2).mul ha_at))
  have hcosh : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => Real.cosh ((1 - ((iotaS2Wit p.2) 2) ^ 2) * psiWit (p.1 1))) p₀ :=
    Real.contDiff_cosh.contMDiff.contMDiffAt.comp p₀ (hq.mul hp_at)
  have hsinhc : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => psiWit (p.1 1) *
        sinhcReal ((1 - ((iotaS2Wit p.2) 2) ^ 2) * psiWit (p.1 1))) p₀ :=
    hp_at.mul (contDiff_sinhcReal.contMDiff.contMDiffAt.comp p₀ (hq.mul hp_at))
  have hsig : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2Wit => sigmaBilinS2 (iotaS2Wit p.2) X₁ X₂) p₀ := by
    have heq : (fun p : Vec2 × S2Wit => sigmaBilinS2 (iotaS2Wit p.2) X₁ X₂) =
        fun p => (X₁ 2 * X₂ 2) -
          (-(iotaS2Wit p.2 1) * X₁ 0 + (iotaS2Wit p.2 0) * X₁ 1) *
          (-(iotaS2Wit p.2 1) * X₂ 0 + (iotaS2Wit p.2 0) * X₂ 1) := by
      funext p; simp [sigmaBilinS2_apply, wCrossFunctional_apply]
    rw [heq]
    exact (contMDiffAt_const (c := X₁ 2 * X₂ 2)).sub
      ((((hξi 1).neg.mul (contMDiffAt_const (c := X₁ 0))).add
        ((hξi 0).mul (contMDiffAt_const (c := X₁ 1)))).mul
       (((hξi 1).neg.mul (contMDiffAt_const (c := X₂ 0))).add
        ((hξi 0).mul (contMDiffAt_const (c := X₂ 1)))))
  have htot := h2α.mul ((hcosh.mul (contMDiffAt_const (c := ⟪X₁, X₂⟫))).add (hsinhc.mul hsig))
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)).contMDiffWithinAt
  simp [bScreenWit_apply, alphaWit]

lemma curveVelocity_ΦWit_u {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-δ0Wit) 0) (ϑ : S2Wit) :
    curveVelocity (I := I₄) (fun s => ΦWit s v ϑ) u = basisVec4 0 := by
  have hfd : HasDerivAt (fun s : ℝ => (ΦWit s v ϑ : Vec4)) (basisVec4 0) u := by
    have hlin : HasDerivAt (fun s : ℝ => joinTimeSpatialCLM4 (s, (2 + v) • iotaS2Wit ϑ))
        (joinTimeSpatialCLM4 (1, 0)) u := by
      have h1 : HasFDerivAt (fun s : ℝ => (s, (2 + v) • iotaS2Wit ϑ))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Vec3)) u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const _ u)
      exact (joinTimeSpatialCLM4.hasFDerivAt.comp u h1).hasDerivAt
    have hev : (fun s : ℝ => (ΦWit s v ϑ : Vec4)) =ᶠ[𝓝 u]
        fun s : ℝ => joinTimeSpatialCLM4 (s, (2 + v) • iotaS2Wit ϑ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      rw [ΦWit_val_of_mem hs hv ϑ, ΦWitVec, joinTimeSpatialCLM4_apply]
    have hbu : joinTimeSpatialCLM4 (1, 0) = basisVec4 0 := by
      ext μ; fin_cases μ <;> simp [joinTimeSpatialCLM4_apply, joinTimeSpatial4, basisVec4] <;> rfl
    rw [hbu] at hlin
    exact hlin.congr_of_eventuallyEq hev
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s => ΦWit s v ϑ) u := by
    let emb : ℝ → Vec2 × S2Wit := fun s =>
      (s • EuclideanSpace.single 0 1 + v • EuclideanSpace.single 1 1, ϑ)
    have hemb : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞ emb u :=
      (((contMDiff_id.smul contMDiff_const).add contMDiff_const).prodMk contMDiff_const).contMDiffAt
    have hp' : emb u ∈ collarUVDomWit ×ˢ (Set.univ : Set S2Wit) := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [emb, hu, hv]
    have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
      isOpen_collarUVDomWit.prod isOpen_univ
    have hcomp := ((hΦ_smooth_ΦWit (emb u) hp').contMDiffAt (hopen.mem_nhds hp')).comp u hemb
    have heq : ((fun p : Vec2 × S2Wit => ΦWit (p.1 0) (p.1 1) p.2) ∘ emb) =
        fun s => ΦWit s v ϑ := by
      funext s; dsimp [emb]; congr 1 <;> simp
    rwa [heq] at hcomp
  rw [curveVelocity_val_opens hcm, hfd.deriv]

lemma curveVelocity_ΦWit_v {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-δ0Wit) 0) (ϑ : S2Wit) :
    curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v = joinTimeSpatial4 0 (iotaS2Wit ϑ) := by
  have hfd : HasDerivAt (fun s : ℝ => (ΦWit u s ϑ : Vec4))
      (joinTimeSpatial4 0 (iotaS2Wit ϑ)) v := by
    have hlin : HasDerivAt (fun s : ℝ => joinTimeSpatialCLM4 (u, (2 + s) • iotaS2Wit ϑ))
        (joinTimeSpatialCLM4 (0, (1 : ℝ) • iotaS2Wit ϑ)) v := by
      have h2s : HasDerivAt (fun s : ℝ => 2 + s) 1 v := by
        simpa using (hasDerivAt_id v).const_add 2
      have hc := (joinTimeSpatialCLM4.hasFDerivAt.comp v
        ((hasFDerivAt_const u v).prodMk (h2s.smul_const (iotaS2Wit ϑ)).hasFDerivAt)).hasDerivAt
      simpa [Function.comp_def] using hc
    have hev : (fun s : ℝ => (ΦWit u s ϑ : Vec4)) =ᶠ[𝓝 v]
        fun s : ℝ => joinTimeSpatialCLM4 (u, (2 + s) • iotaS2Wit ϑ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
      rw [ΦWit_val_of_mem hu hs ϑ, ΦWitVec, joinTimeSpatialCLM4_apply]
    simpa [one_smul, joinTimeSpatialCLM4_apply] using hlin.congr_of_eventuallyEq hev
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s => ΦWit u s ϑ) v := by
    let emb : ℝ → Vec2 × S2Wit := fun s =>
      (u • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1, ϑ)
    have hemb : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞ emb v :=
      ((contMDiff_const.add (contMDiff_id.smul contMDiff_const)).prodMk contMDiff_const).contMDiffAt
    have hp' : emb v ∈ collarUVDomWit ×ˢ (Set.univ : Set S2Wit) := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [emb, hu, hv]
    have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
      isOpen_collarUVDomWit.prod isOpen_univ
    have hcomp := ((hΦ_smooth_ΦWit (emb v) hp').contMDiffAt (hopen.mem_nhds hp')).comp v hemb
    have heq : ((fun p : Vec2 × S2Wit => ΦWit (p.1 0) (p.1 1) p.2) ∘ emb) =
        fun s => ΦWit u s ϑ := by
      funext s; dsimp [emb]; congr 1 <;> simp
    rwa [heq] at hcomp
  rw [curveVelocity_val_opens hcm, hfd.deriv]

lemma mfderiv_ΦWit_ϑ {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (-δ0Wit) 0) (ϑ : S2Wit) (w : TangentSpace I₂ ϑ) :
    mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ w =
      joinTimeSpatial4 0 ((2 + v) • dIotaS2Wit ϑ w) := by
  let f : S2Wit → MWit := fun z => ΦWit u v z
  have hf_cm : ContMDiffAt I₂ I₄ ∞ f ϑ := by
    let emb : S2Wit → Vec2 × S2Wit := fun z =>
      (u • EuclideanSpace.single 0 1 + v • EuclideanSpace.single 1 1, z)
    have hemb : ContMDiffAt I₂ (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞ emb ϑ :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hp' : emb ϑ ∈ collarUVDomWit ×ˢ (Set.univ : Set S2Wit) := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [emb, hu, hv]
    have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
      isOpen_collarUVDomWit.prod isOpen_univ
    have hcomp := ((hΦ_smooth_ΦWit (emb ϑ) hp').contMDiffAt (hopen.mem_nhds hp')).comp ϑ hemb
    have heq : ((fun p : Vec2 × S2Wit => ΦWit (p.1 0) (p.1 1) p.2) ∘ emb) = f := by
      funext z; dsimp [emb, f]; congr 1 <;> simp
    rwa [heq] at hcomp
  have hval_id : mfderiv I₄ I₄ (Subtype.val : MWit → Vec4) (f ϑ) =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := f ϑ)
  have hcomp_val : (mfderiv I₂ I₄ ((Subtype.val : MWit → Vec4) ∘ f) ϑ w : Vec4) =
      (mfderiv I₂ I₄ f ϑ w : Vec4) := by
    have hc := DFunLike.congr_fun (mfderiv_comp ϑ
      ((contMDiff_val_opens shellOpenM (f ϑ)).mdifferentiableAt (by simp))
      (hf_cm.mdifferentiableAt (by simp))) w
    change (mfderiv I₂ I₄ ((Subtype.val : MWit → Vec4) ∘ f) ϑ w : Vec4) =
      (mfderiv I₄ I₄ (Subtype.val : MWit → Vec4) (f ϑ)) (mfderiv I₂ I₄ f ϑ w) at hc
    rw [hc, hval_id]; rfl
  change (mfderiv I₂ I₄ f ϑ w : Vec4) = _
  rw [← hcomp_val]
  let L_sp : Vec3 →L[ℝ] Vec4 :=
    joinTimeSpatialCLM4.comp ((0 : Vec3 →L[ℝ] ℝ).prod ((2 + v) • ContinuousLinearMap.id ℝ Vec3))
  have hfun_eq : ((Subtype.val : MWit → Vec4) ∘ f) =
      fun z : S2Wit => joinTimeSpatial4 u 0 + L_sp (iotaS2Wit z) := by
    funext z
    dsimp [f, L_sp]
    rw [ΦWit_val_of_mem hu hv z, ΦWitVec, joinTimeSpatialCLM4_apply,
      joinTimeSpatial4_eq_basis, joinTimeSpatial4_eq_basis, joinTimeSpatial4_eq_basis]
    simp; abel
  rw [hfun_eq]
  let T_aff : Vec3 → Vec4 := fun x => joinTimeSpatial4 u 0 + L_sp x
  have hT_fd : HasFDerivAt T_aff L_sp (iotaS2Wit ϑ) := by
    simpa [T_aff] using (L_sp.hasFDerivAt (x := iotaS2Wit ϑ)).const_add (joinTimeSpatial4 u 0)
  have hT_mf : (mfderiv 𝓘(ℝ, Vec3) I₄ T_aff (iotaS2Wit ϑ) : Vec3 →L[ℝ] Vec4) = L_sp := by
    rw [mfderiv_eq_fderiv]; exact hT_fd.fderiv
  have hch := DFunLike.congr_fun (mfderiv_comp ϑ (hT_fd.differentiableAt.mdifferentiableAt)
    ((contMDiff_iotaS2Wit ϑ).mdifferentiableAt (by simp))) w
  change (mfderiv I₂ I₄ (T_aff ∘ iotaS2Wit) ϑ w : Vec4) =
    (mfderiv 𝓘(ℝ, Vec3) I₄ T_aff (iotaS2Wit ϑ) : Vec3 →L[ℝ] Vec4) (dIotaS2Wit ϑ w) at hch
  have hTd := DFunLike.congr_fun hT_mf (dIotaS2Wit ϑ w)
  change (mfderiv 𝓘(ℝ, Vec3) I₄ T_aff (iotaS2Wit ϑ) : Vec3 →L[ℝ] Vec4) (dIotaS2Wit ϑ w) =
    L_sp (dIotaS2Wit ϑ w) at hTd
  change (mfderiv I₂ I₄ (T_aff ∘ iotaS2Wit) ϑ w : Vec4) = _
  rw [hch, hTd]
  dsimp [L_sp]; rw [joinTimeSpatialCLM4_apply]; simp

lemma hmetric_ΦWit :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ v ∈ Set.Ioo (-δ0Wit) 0, ∀ ϑ : S2Wit,
      let q := ΦWit u v ϑ
      let du_vec := curveVelocity (I := I₄) (fun s => ΦWit s v ϑ) u
      let dv_vec := curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v
      let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ
      let L_vec := dv_vec + ι_tan (bvCollarWit u v ϑ)
      gWit.form q L_vec L_vec = 0 ∧
      gWit.form q du_vec du_vec = 0 ∧
      gWit.form q L_vec du_vec = -2 * ΩSqCollarWit u v ϑ ∧
      (∀ w : TangentSpace I₂ ϑ,
        gWit.form q L_vec (ι_tan w) = 0 ∧ gWit.form q du_vec (ι_tan w) = 0) ∧
      (∀ w₁ w₂ : TangentSpace I₂ ϑ,
        gWit.form q (ι_tan w₁) (ι_tan w₂) = γScreenWit u v ϑ w₁ w₂) ∧
      gWit.form q (TWit.field q) L_vec < 0 ∧
      gWit.form q (TWit.field q) du_vec < 0 := by
  intro u hu v hv ϑ
  dsimp only [bvCollarWit]
  simp only [map_zero, add_zero]
  rw [curveVelocity_ΦWit_u hu hv ϑ, curveVelocity_ΦWit_v hu hv ϑ]
  let q := ΦWit u v ϑ
  have hq_val : (q : Vec4) = ΦWitVec u v ϑ := ΦWit_val_of_mem hu hv ϑ
  have hr_q : rSpatial4 (q : Vec4) = 2 + v := by rw [hq_val, rSpatial4_ΦWitVec u hv.1 ϑ]
  have h2v : 0 < 2 + v := by linarith [one_lt_two_sub_δ0Wit, hv.1]
  have hr_pos : 0 < rSpatial4 (q : Vec4) := by linarith
  have hξ_q : xiSpatial4 (q : Vec4) = iotaS2Wit ϑ := by rw [hq_val, xiSpatial4_ΦWitVec u hv.1 ϑ]
  have hv_eff : rSpatial4 (q : Vec4) - 2 = v := by linarith
  have hdu0 : (basisVec4 0 : Vec4) 0 = 1 := by simp [basisVec4]
  have hdu_sp : spatialProj4 (basisVec4 0) = 0 := by
    ext k; fin_cases k <;> simp [spatialProj4, basisVec4, EuclideanSpace.single]
  have hdu_dv : dvCLM4 (q : Vec4) (basisVec4 0) = 0 := by simp [dvCLM4_apply, hdu_sp]
  have hdu_vp : vPerpCLM4 (q : Vec4) (basisVec4 0) = 0 := by
    simp [vPerpCLM4_apply, hdu_sp]
  let dv_v : Vec4 := joinTimeSpatial4 0 (iotaS2Wit ϑ)
  have hdv0 : dv_v 0 = 0 := rfl
  have hdv_dv : dvCLM4 (q : Vec4) dv_v = 1 := by
    rw [dvCLM4_apply, hξ_q]; dsimp [dv_v]; rw [spatialProj4_joinTimeSpatial4]
    have := inner_xiSpatial4_self hr_pos; rwa [hξ_q] at this
  have hdv_vp : vPerpCLM4 (q : Vec4) dv_v = 0 := by
    rw [vPerpCLM4_apply]; rw [← dvCLM4_apply, hdv_dv, hξ_q]; dsimp [dv_v]
    rw [spatialProj4_joinTimeSpatial4, one_smul, sub_self, smul_zero]
  have htan_0 : ∀ w : TangentSpace I₂ ϑ, (show Vec4 from mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ w) 0 = 0 := by
    intro w; rw [mfderiv_ΦWit_ϑ hu hv ϑ w]; rfl
  have htan_dv : ∀ w : TangentSpace I₂ ϑ,
      dvCLM4 (q : Vec4) (mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ w) = 0 := by
    intro w
    rw [mfderiv_ΦWit_ϑ hu hv ϑ w, dvCLM4_apply, hξ_q, spatialProj4_joinTimeSpatial4,
      inner_smul_right, inner_iotaS2Wit_dIotaS2Wit_self, mul_zero]
  have htan_vp : ∀ w : TangentSpace I₂ ϑ,
      vPerpCLM4 (q : Vec4) (mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ w) = dIotaS2Wit ϑ w := by
    intro w
    rw [vPerpCLM4_apply, ← dvCLM4_apply, htan_dv w, zero_smul, sub_zero, mfderiv_ΦWit_ϑ hu hv ϑ w,
      spatialProj4_joinTimeSpatial4, hr_q, inv_smul_smul₀ h2v.ne']
  have hΩ_pos : 0 < ΩSqCollarWit u v ϑ := hΩ_pos_ΦWit u hu v hv ϑ
  have hT_eq : (TWit.field q : Vec4) = basisVec4 0 + dv_v := by
    dsimp [TWit, dv_v]; rw [hξ_q]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) dv_v dv_v = 0
    rw [formHalfWit_apply, hdv0, hdv_dv, hdv_vp]; simp
  · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) (basisVec4 0) (basisVec4 0) = 0
    rw [formHalfWit_apply, hdu0, hdu_dv, hdu_vp]; simp
  · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) dv_v (basisVec4 0) = _
    rw [formHalfWit_apply, hv_eff, hξ_q, hdv0, hdv_dv, hdv_vp, hdu0, hdu_dv, hdu_vp]
    simp [ΩSqCollarWit]
  · intro w
    constructor
    · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) dv_v _ = 0
      rw [formHalfWit_apply, hdv0, hdv_vp, htan_0 w]; simp
    · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) (basisVec4 0) _ = 0
      rw [formHalfWit_apply, hdu_dv, hdu_vp, htan_dv w]; simp
  · intro w₁ w₂
    change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) _ _ = _
    rw [formHalfWit_apply, hv_eff, hξ_q, htan_0 w₁, htan_0 w₂, htan_dv w₁, htan_dv w₂,
      htan_vp w₁, htan_vp w₂]
    simp [γScreenWit]
  · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) (TWit.field q) dv_v < 0
    rw [hT_eq, formHalfWit_apply, hv_eff, hξ_q, hdv0, hdv_dv, hdv_vp]
    have hsum0 : (basisVec4 0 + dv_v : Vec4) 0 = 1 := by simp [basisVec4, dv_v, joinTimeSpatial4]
    rw [hsum0]; simp only [map_zero, mul_one, add_zero]
    unfold ΩSqCollarWit at hΩ_pos
    linarith
  · change formHalfWit (q : Vec4) (rSpatial4 (q : Vec4) - 2) (TWit.field q) (basisVec4 0) < 0
    rw [hT_eq, formHalfWit_apply, hv_eff, hξ_q, hdu0, hdu_dv, hdu_vp]
    have hsum_dv : dvCLM4 (q : Vec4) (basisVec4 0 + dv_v) = 1 := by
      rw [map_add, hdu_dv, hdv_dv, zero_add]
    rw [hsum_dv]; simp only [map_zero, mul_zero, mul_one, zero_add, add_zero]
    unfold ΩSqCollarWit at hΩ_pos
    linarith

/-! ### 2. Open-Domain Vector Field Calculus on `MWit` and `∇_{e₄} e₄ = 0` -/

lemma smoothTangentFieldOn_of_contDiffOn
    {W : Set Vec4} (hW : IsOpen W) {V_mod : Vec4 → Vec4}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V_mod W) :
    SmoothTangentFieldOn4 {x : MWit | (x : Vec4) ∈ W}
      (fun x : MWit => (V_mod (x : Vec4) : TangentSpace I₄ x)) := by
  intro x₀ hx₀
  let c := chartAt Vec4 x₀
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ MWit := IsManifold.chart_mem_maximalAtlas x₀
  have hval : ContMDiffAt I₄ I₄ ∞ (Subtype.val : MWit → Vec4) x₀ :=
    contMDiff_val_opens shellOpenM x₀
  have hcoord : ∀ μ : Fin 4,
      ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun x : MWit => V_mod (x : Vec4) μ) x₀ := fun μ =>
    ((((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV).contDiffAt
      (hW.mem_nhds hx₀)).contMDiffAt).comp x₀ hval
  have hterm : ∀ μ : Fin 4,
      ContMDiffAt I₄ (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
        (fun x : MWit => TotalSpace.mk' Vec4 (E := TangentSpace I₄) x
          (V_mod (x : Vec4) μ • AtlasChart.field c (basisVec4 μ) x)) x₀ := fun μ =>
    (hcoord μ).smul_section (AtlasChart.field_smooth c hc (basisVec4 μ) (mem_chart_source Vec4 x₀))
  have hsum := ((hterm 0).add_section (hterm 1)).add_section ((hterm 2).add_section (hterm 3))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).contMDiffWithinAt
  change TotalSpace.mk' Vec4 (E := TangentSpace I₄) x (V_mod (x : Vec4)) =
    TotalSpace.mk' Vec4 (E := TangentSpace I₄) x
      ((V_mod (x : Vec4) 0 • AtlasChart.field c (basisVec4 0) x +
        V_mod (x : Vec4) 1 • AtlasChart.field c (basisVec4 1) x) +
       (V_mod (x : Vec4) 2 • AtlasChart.field c (basisVec4 2) x +
        V_mod (x : Vec4) 3 • AtlasChart.field c (basisVec4 3) x))
  congr 1
  rw [open_frame shellOpenM (p := x₀) (x := x),
      open_frame shellOpenM (p := x₀) (x := x),
      open_frame shellOpenM (p := x₀) (x := x),
      open_frame shellOpenM (p := x₀) (x := x)]
  change V_mod (x : Vec4) =
    (V_mod (x : Vec4) 0 • basisVec4 0 + V_mod (x : Vec4) 1 • basisVec4 1) +
    (V_mod (x : Vec4) 2 • basisVec4 2 + V_mod (x : Vec4) 3 • basisVec4 3)
  ext ν; fin_cases ν <;> simp [basisVec4]

lemma mlieBracket_opens_eq {V_mod W_mod : Vec4 → Vec4} {q : MWit}
    (hV : ContDiffAt ℝ (⊤ : ℕ∞) V_mod (q : Vec4))
    (hW : ContDiffAt ℝ (⊤ : ℕ∞) W_mod (q : Vec4)) :
    VectorField.mlieBracket I₄
      (fun x : MWit => (V_mod (x : Vec4) : TangentSpace I₄ x))
      (fun x : MWit => (W_mod (x : Vec4) : TangentSpace I₄ x)) q =
    fderiv ℝ W_mod (q : Vec4) (V_mod (q : Vec4)) -
      fderiv ℝ V_mod (q : Vec4) (W_mod (q : Vec4)) := by
  let c := chartAt Vec4 q
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ MWit := IsManifold.chart_mem_maximalAtlas q
  have hq : q ∈ c.source := mem_chart_source Vec4 q
  have hc_apply : ∀ x : MWit, c x = (x : Vec4) := fun _ => rfl
  have hpull_V : VectorField.mpullback I₄ I₄ c V_mod =
      fun x : MWit => (V_mod (x : Vec4) : TangentSpace I₄ x) := by
    funext x
    change AtlasChart.field c (V_mod (c x)) x = V_mod (x : Vec4)
    rw [open_frame shellOpenM (p := q) (x := x), hc_apply]
  have hpull_W : VectorField.mpullback I₄ I₄ c W_mod =
      fun x : MWit => (W_mod (x : Vec4) : TangentSpace I₄ x) := by
    funext x
    change AtlasChart.field c (W_mod (c x)) x = W_mod (x : Vec4)
    rw [open_frame shellOpenM (p := q) (x := x), hc_apply]
  rw [← hpull_V, ← hpull_W]
  have hV_md : MDifferentiableAt I₄ (I₄).tangent
      (fun w => TotalSpace.mk' Vec4 (E := TangentSpace I₄) w (V_mod w)) (c q) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (by rw [hc_apply]; exact hV.of_le (by simp))).mdifferentiableAt one_ne_zero
  have hW_md : MDifferentiableAt I₄ (I₄).tangent
      (fun w => TotalSpace.mk' Vec4 (E := TangentSpace I₄) w (W_mod w)) (c q) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (by rw [hc_apply]; exact hW.of_le (by simp))).mdifferentiableAt one_ne_zero
  let : IsManifold I₄ (minSmoothness ℝ 2) MWit := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₄ 2 MWit)
  have hnat := VectorField.mpullback_mlieBracket (I := I₄) (I' := I₄) (f := c)
    (V := V_mod) (W := W_mod) hV_md hW_md (contMDiffAt_of_mem_maximalAtlas hc hq) (by simp)
  rw [← hnat]
  change AtlasChart.field c (VectorField.mlieBracket I₄ V_mod W_mod (c q)) q = _
  rw [open_frame shellOpenM (p := q) (x := q), hc_apply,
      ← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change (fderivWithin ℝ W_mod Set.univ (q : Vec4)) (V_mod (q : Vec4)) -
      (fderivWithin ℝ V_mod Set.univ (q : Vec4)) (W_mod (q : Vec4)) = _
  rw [fderivWithin_univ, fderivWithin_univ]

lemma scalarRate4_opens_eq {f : MWit → ℝ} {F_mod : Vec4 → ℝ} {q : MWit}
    (hev : f =ᶠ[𝓝 q] fun x : MWit => F_mod (x : Vec4))
    (hF : DifferentiableAt ℝ F_mod (q : Vec4)) (v : TangentSpace I₄ q) :
    scalarRate4 f q v = fderiv ℝ F_mod (q : Vec4) v := by
  unfold scalarRate4
  have hcongr := DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := I₄) (I' := 𝓘(ℝ, ℝ)) hev) v
  change (mfderiv I₄ 𝓘(ℝ, ℝ) f q v : ℝ) =
    (mfderiv I₄ 𝓘(ℝ, ℝ) (F_mod ∘ (Subtype.val : MWit → Vec4)) q v : ℝ) at hcongr
  have hc := DFunLike.congr_fun (mfderiv_comp q hF.mdifferentiableAt
    ((contMDiff_val_opens shellOpenM q).mdifferentiableAt (by simp))) v
  change (mfderiv I₄ 𝓘(ℝ, ℝ) (F_mod ∘ (Subtype.val : MWit → Vec4)) q v : ℝ) =
    (mfderiv I₄ 𝓘(ℝ, ℝ) F_mod (q : Vec4) : Vec4 →L[ℝ] ℝ)
      ((mfderiv I₄ I₄ (Subtype.val : MWit → Vec4) q : Vec4 →L[ℝ] Vec4) v) at hc
  have hid : (mfderiv I₄ I₄ (Subtype.val : MWit → Vec4) q : Vec4 →L[ℝ] Vec4) =
      ContinuousLinearMap.id ℝ Vec4 := mfderiv_extChartAt_self (I := I₄) (x := q)
  rw [hid, mfderiv_eq_fderiv] at hc
  exact hcongr.trans hc

def R_mod (w : Vec4) : Vec4 :=
  joinTimeSpatial4 0 (xiSpatial4 w)

def S_mod (U_ang : Vec3 → Vec3) (w : Vec4) : Vec4 :=
  rSpatial4 w • joinTimeSpatial4 0 (U_ang (xiSpatial4 w))

lemma contDiffOn_R_mod : ContDiffOn ℝ (⊤ : ℕ∞) R_mod {w : Vec4 | 0 < rSpatial4 w} := by
  have heq : R_mod = fun w : Vec4 => joinTimeSpatialCLM4 (0, xiSpatial4 w) :=
    funext fun w => (joinTimeSpatialCLM4_apply 0 (xiSpatial4 w)).symm
  rw [heq]
  exact joinTimeSpatialCLM4.contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk contDiffOn_xiSpatial4)

lemma hasFDerivAt_R_mod {w : Vec4} (hr : 0 < rSpatial4 w) :
    HasFDerivAt R_mod
      (joinTimeSpatialCLM4.comp ((0 : Vec4 →L[ℝ] ℝ).prod (vPerpCLM4 w))) w := by
  have heq : R_mod = fun z : Vec4 => joinTimeSpatialCLM4 (0, xiSpatial4 z) :=
    funext fun z => (joinTimeSpatialCLM4_apply 0 (xiSpatial4 z)).symm
  rw [heq]
  exact joinTimeSpatialCLM4.hasFDerivAt.comp w
    ((hasFDerivAt_const (0 : ℝ) w).prodMk (hasFDerivAt_xiSpatial4 hr))

/-- Radial ray `s ↦ w + s • R_mod w` preserves `xiSpatial4` and shifts `rSpatial4` by `+ s`. -/
lemma rSpatial4_add_smul_R_mod {w : Vec4} (hr : 0 < rSpatial4 w) {s : ℝ}
    (hs : -rSpatial4 w < s) :
    rSpatial4 (w + s • R_mod w) = rSpatial4 w + s ∧
      xiSpatial4 (w + s • R_mod w) = xiSpatial4 w := by
  have hsp : spatialProj4 (w + s • R_mod w) = (rSpatial4 w + s) • xiSpatial4 w := by
    have hw_sp : spatialProj4 w = rSpatial4 w • xiSpatial4 w := by
      unfold xiSpatial4; rw [smul_inv_smul₀ hr.ne']
    have hmap : spatialProj4 (w + s • R_mod w) =
        spatialProj4 w + s • spatialProj4 (R_mod w) := by
      simp [ ← spatialProjCLM4_apply]
    rw [hmap, hw_sp, R_mod, spatialProj4_joinTimeSpatial4, add_smul]
  have hrs_pos : 0 < rSpatial4 w + s := by linarith
  have hr_eq : rSpatial4 (w + s • R_mod w) = rSpatial4 w + s := by
    rw [rSpatial4_eq_norm, hsp, norm_smul, Real.norm_of_nonneg hrs_pos.le,
      norm_xiSpatial4 hr, mul_one]
  refine ⟨hr_eq, ?_⟩
  conv_lhs => unfold xiSpatial4
  rw [hr_eq, hsp, inv_smul_smul₀ hrs_pos.ne']

/-- 1D radial directional derivative helper: `fderiv ℝ H w (R_mod w)` equals the 1D `s`-derivative
of `s ↦ H (w + s • R_mod w)` at `s = 0`. -/
lemma fderiv_apply_R_mod_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Vec4 → E} {w : Vec4} {d : E}
    (hH : DifferentiableAt ℝ H w)
    (hd : HasDerivAt (fun s : ℝ => H (w + s • R_mod w)) d 0) :
    fderiv ℝ H w (R_mod w) = d := by
  have hray : HasDerivAt (fun s : ℝ => w + s • R_mod w) (R_mod w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (R_mod w)).const_add w
  have h0 : w + (0 : ℝ) • R_mod w = w := by simp
  have hH0 : HasFDerivAt H (fderiv ℝ H w) (w + (0 : ℝ) • R_mod w) := by
    simpa only [h0] using hH.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => H (w + s • R_mod w)) (fderiv ℝ H w (R_mod w)) 0 := by
    simpa [Function.comp_def] using hH0.comp_hasDerivAt 0 hray
  exact hcomp.unique hd

/-- Exact radial-angular Lie commutator cancellation `[R_mod, S_mod U_ang] = 0` for any smooth
sphere-tangent field `U_ang` (`⟪ξ, U_ang ξ⟫ = 0`). -/
lemma fderiv_S_mod_sub_R_mod_eq_zero {U_ang : Vec3 → Vec3} {w : Vec4}
    (hr : 0 < rSpatial4 w)
    (hU : DifferentiableAt ℝ U_ang (xiSpatial4 w))
    (hperp : ⟪xiSpatial4 w, U_ang (xiSpatial4 w)⟫ = 0) :
    fderiv ℝ (S_mod U_ang) w (R_mod w) - fderiv ℝ R_mod w (S_mod U_ang w) = 0 := by
  have hS_diff : DifferentiableAt ℝ (S_mod U_ang) w := by
    have heq : S_mod U_ang = fun z : Vec4 =>
        rSpatial4 z • joinTimeSpatialCLM4 (0, U_ang (xiSpatial4 z)) :=
      funext fun z => by simp [S_mod, joinTimeSpatialCLM4_apply]
    rw [heq]
    exact (hasFDerivAt_rSpatial4 hr).differentiableAt.smul
      (joinTimeSpatialCLM4.differentiableAt.comp w
        ((differentiableAt_const (0 : ℝ)).prodMk
          (hU.comp w (hasFDerivAt_xiSpatial4 hr).differentiableAt)))
  have hd1 : fderiv ℝ (S_mod U_ang) w (R_mod w) =
      joinTimeSpatial4 0 (U_ang (xiSpatial4 w)) := by
    refine fderiv_apply_R_mod_eq_deriv hS_diff ?_
    have hlin : HasDerivAt
        (fun s : ℝ => (rSpatial4 w + s) • joinTimeSpatial4 0 (U_ang (xiSpatial4 w)))
        (joinTimeSpatial4 0 (U_ang (xiSpatial4 w))) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (rSpatial4 w)).smul_const
        (joinTimeSpatial4 0 (U_ang (xiSpatial4 w))))
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hr)] with s hs
    obtain ⟨hr_s, hξ_s⟩ := rSpatial4_add_smul_R_mod hr hs
    simp [S_mod, hr_s, hξ_s]
  have hd2 : fderiv ℝ R_mod w (S_mod U_ang w) =
      joinTimeSpatial4 0 (U_ang (xiSpatial4 w)) := by
    rw [(hasFDerivAt_R_mod hr).fderiv]
    have hsp_S : spatialProj4 (S_mod U_ang w) = rSpatial4 w • U_ang (xiSpatial4 w) := by
      rw [← spatialProjCLM4_apply, S_mod, map_smul, spatialProjCLM4_apply, spatialProj4_joinTimeSpatial4]
    have hdv_S : dvCLM4 w (S_mod U_ang w) = 0 := by
      rw [dvCLM4_apply, hsp_S, inner_smul_right, hperp, mul_zero]
    have hvp_S : vPerpCLM4 w (S_mod U_ang w) = U_ang (xiSpatial4 w) := by
      rw [vPerpCLM4_apply, ← dvCLM4_apply, hdv_S, zero_smul, sub_zero, hsp_S,
        inv_smul_smul₀ hr.ne']
    simp [hvp_S, joinTimeSpatialCLM4_apply]
  rw [hd1, hd2, sub_self]

def WShellOpen4 : Set Vec4 :=
  {w : Vec4 | 2 - δ0Wit < rSpatial4 w ∧ rSpatial4 w < 2}

lemma isOpen_WShellOpen4 : IsOpen WShellOpen4 :=
  (isOpen_lt continuous_const continuous_rSpatial4).inter
    (isOpen_lt continuous_rSpatial4 continuous_const)

lemma mem_WShellOpen4_of_M (x : MWit) : (x : Vec4) ∈ WShellOpen4 :=
  ⟨x.2.2.2.1, x.2.2.2.2⟩

lemma rSpatial4_pos_of_WShellOpen4 {w : Vec4} (hw : w ∈ WShellOpen4) :
    0 < rSpatial4 w := by
  linarith [hw.1, one_lt_two_sub_δ0Wit]

def Ω_mod (w : Vec4) : ℝ :=
  omegaSqWit (rSpatial4 w - 2) (xiSpatial4 w)

lemma Ω_mod_pos {w : Vec4} (hw : w ∈ WShellOpen4) : 0 < Ω_mod w := by
  have hr := rSpatial4_pos_of_WShellOpen4 hw
  exact lt_of_lt_of_le zero_lt_one
    (omegaSqWit_bounds (by linarith [hw.1]) (by linarith [hw.2]) (xiSpatial4_mem_sphere hr)).1

lemma contDiffOn_Ω_mod : ContDiffOn ℝ (⊤ : ℕ∞) Ω_mod WShellOpen4 := by
  have hr_sub : WShellOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
    fun _ hw => rSpatial4_pos_of_WShellOpen4 hw
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => rSpatial4 w - 2) WShellOpen4 :=
    (contDiffOn_rSpatial4.mono hr_sub).sub contDiffOn_const
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => aLogWit (rSpatial4 w - 2)) WShellOpen4 :=
    contDiffOn_aLogWit.comp hv fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hξ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (xiSpatial4 w) 2) WShellOpen4 :=
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contDiffOn_xiSpatial4.mono hr_sub)
  have hα : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => (1 - ((xiSpatial4 w) 2) ^ 2) ^ 2 * aLogWit (rSpatial4 w - 2)) WShellOpen4 :=
    ((contDiffOn_const.sub (hξ2.pow 2)).pow 2).mul ha
  exact Real.contDiff_exp.comp_contDiffOn hα

def e₄_mod (w : Vec4) : Vec4 :=
  (Ω_mod w)⁻¹ • R_mod w

def e₄_wit (x : MWit) : TangentSpace I₄ x :=
  e₄_mod (x : Vec4)

lemma contDiffOn_e₄_mod : ContDiffOn ℝ (⊤ : ℕ∞) e₄_mod WShellOpen4 :=
  (contDiffOn_Ω_mod.inv fun _ hw => (Ω_mod_pos hw).ne').smul
    (contDiffOn_R_mod.mono fun _ hw => rSpatial4_pos_of_WShellOpen4 hw)

lemma smooth_e₄_wit : SmoothTangentFieldOn4 (Set.univ : Set MWit) e₄_wit := by
  have h := smoothTangentFieldOn_of_contDiffOn isOpen_WShellOpen4 contDiffOn_e₄_mod
  exact h.mono fun x _ => mem_WShellOpen4_of_M x

lemma form_e₄_wit (x : MWit) (Z : Vec4) :
    gWit.form x (e₄_wit x) Z = -2 * (Z 0) := by
  have hw := mem_WShellOpen4_of_M x
  have hr := rSpatial4_pos_of_WShellOpen4 hw
  have hΩ_ne : Ω_mod (x : Vec4) ≠ 0 := (Ω_mod_pos hw).ne'
  have hR0 : (R_mod (x : Vec4)) 0 = 0 := rfl
  have hR_dv : dvCLM4 (x : Vec4) (R_mod (x : Vec4)) = 1 := by
    rw [dvCLM4_apply, R_mod, spatialProj4_joinTimeSpatial4, inner_xiSpatial4_self hr]
  have hR_vp : vPerpCLM4 (x : Vec4) (R_mod (x : Vec4)) = 0 := by
    rw [vPerpCLM4_apply, ← dvCLM4_apply, hR_dv, R_mod, spatialProj4_joinTimeSpatial4, one_smul, sub_self, smul_zero]
  change formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2) (e₄_mod (x : Vec4)) Z = -2 * (Z 0)
  dsimp [e₄_mod]
  rw [map_smul, smul_apply, smul_eq_mul, formHalfWit_apply, hR0, hR_dv, hR_vp]
  simp only [map_zero, zero_apply, zero_mul, one_mul, zero_add, add_zero]
  dsimp [Ω_mod] at hΩ_ne ⊢
  field_simp [hΩ_ne]

lemma e₄_wit_ne_zero (x : MWit) : e₄_wit x ≠ 0 := by
  intro h0
  have h := form_e₄_wit x (basisVec4 0)
  have hzero : gWit.form x (e₄_wit x) (basisVec4 0) = 0 := by
    rw [h0]; simp
  rw [hzero] at h
  simp [basisVec4] at h

private lemma mfderiv_eventually_const_zero (f : MWit → ℝ) (c : ℝ) {p : MWit}
    (h : f =ᶠ[𝓝 p] fun _ => c) (v : TangentSpace I₄ p) :
    mfderiv I₄ 𝓘(ℝ, ℝ) f p v = 0 := by
  rw [h.mfderiv_eq]; simp

/-- Affine null geodesic identity `∇_{e₄_wit} e₄_wit = 0` everywhere on `MWit`. -/
theorem along_cLCWit_e₄_wit_zero (x₀ : MWit) :
    along cLCWit e₄_wit e₄_wit x₀ = 0 := by
  have he₄_d : MDiffTangentFieldAt4 e₄_wit x₀ :=
    ((smooth_e₄_wit x₀ trivial).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  -- Helper: `gWit(∇_{e₄} e₄, Z x₀) = 0` whenever `gWit(e₄, Z)` is constant and `(Z x) 0` is constant
  have hperp_Z : ∀ (Z_mod : Vec4 → Vec4) (c_val : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) Z_mod WShellOpen4 →
      (∀ x : MWit, gWit.form x (e₄_wit x) (Z_mod (x : Vec4)) = c_val) →
      (duCLM4 (VectorField.mlieBracket I₄
          (fun x : MWit => (Z_mod (x : Vec4) : TangentSpace I₄ x)) e₄_wit x₀) = 0) →
      gWit.form x₀ (along cLCWit e₄_wit e₄_wit x₀) (Z_mod (x₀ : Vec4)) = 0 := by
    intro Z_mod c_val hZ_cd hpair hbr0
    let Z_f : PseudoRiemannianMetric.TangentField I₄ MWit :=
      fun x => (Z_mod (x : Vec4) : TangentSpace I₄ x)
    have hZ_sm : SmoothTangentFieldOn4 (Set.univ : Set MWit) Z_f :=
      (smoothTangentFieldOn_of_contDiffOn isOpen_WShellOpen4 hZ_cd).mono
        fun x _ => mem_WShellOpen4_of_M x
    have hZ_d : MDiffTangentFieldAt4 Z_f x₀ :=
      ((hZ_sm x₀ trivial).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    -- `e₄(g(e₄, Z)) = g(∇_{e₄} e₄, Z) + g(e₄, ∇_{e₄} Z) = 0`
    have hev_pair : gWit.toPseudoRiemannianMetric.pairField e₄_wit Z_f =ᶠ[𝓝 x₀]
        fun _ => c_val := Filter.Eventually.of_forall hpair
    have hrate1 : (0 : ℝ) =
        gWit.form x₀ (cLCWit e₄_wit x₀ (e₄_wit x₀)) (Z_f x₀) +
        gWit.form x₀ (e₄_wit x₀) (cLCWit Z_f x₀ (e₄_wit x₀)) := by
      have h0 := mfderiv_eventually_const_zero _ c_val hev_pair (e₄_wit x₀)
      have hc1 := hcompat_cLCWit x₀ e₄_wit Z_f he₄_d hZ_d (e₄_wit x₀)
      rw [h0] at hc1
      have hs1 := gWit.symmetric x₀ (cLCWit Z_f x₀ (e₄_wit x₀)) (e₄_wit x₀)
      change (0 : ℝ) = gWit.form x₀ (cLCWit e₄_wit x₀ (e₄_wit x₀)) (Z_f x₀) +
        gWit.form x₀ (cLCWit Z_f x₀ (e₄_wit x₀)) (e₄_wit x₀) at hc1
      linarith [hc1, hs1]
    -- `Z(g(e₄, e₄)) = 2 g(∇_Z e₄, e₄) = 0`
    have hev_null : gWit.toPseudoRiemannianMetric.pairField e₄_wit e₄_wit =ᶠ[𝓝 x₀]
        fun _ => (0 : ℝ) :=
      Filter.Eventually.of_forall fun x => by
        change gWit.form x (e₄_wit x) (e₄_wit x) = 0
        rw [form_e₄_wit]; simp [e₄_wit, e₄_mod, R_mod, joinTimeSpatial4]
    have hrate2 : (0 : ℝ) =
        gWit.form x₀ (cLCWit e₄_wit x₀ (Z_f x₀)) (e₄_wit x₀) +
        gWit.form x₀ (cLCWit e₄_wit x₀ (Z_f x₀)) (e₄_wit x₀) := by
      have h0 := mfderiv_eventually_const_zero _ 0 hev_null (Z_f x₀)
      rw [← h0]; exact hcompat_cLCWit x₀ e₄_wit e₄_wit he₄_d he₄_d (Z_f x₀)
    have hsym_Ze4 := gWit.symmetric x₀ (cLCWit e₄_wit x₀ (Z_f x₀)) (e₄_wit x₀)
    have hD_Ze4 : gWit.form x₀ (e₄_wit x₀) (cLCWit e₄_wit x₀ (Z_f x₀)) = 0 := by linarith
    -- Torsion-freeness: `∇_Z e₄ - ∇_{e₄} Z = [Z, e₄]`
    have htor : cLCWit e₄_wit x₀ (Z_f x₀) - cLCWit Z_f x₀ (e₄_wit x₀) =
        VectorField.mlieBracket I₄ Z_f e₄_wit x₀ :=
      cLCWit.torsion_eq_zero_iff.mp htorsion_cLCWit hZ_d he₄_d
    have hbr_pair : gWit.form x₀ (e₄_wit x₀) (VectorField.mlieBracket I₄ Z_f e₄_wit x₀) = 0 := by
      rw [form_e₄_wit, ← duCLM4_apply, hbr0, mul_zero]
    have hD_e4Z : gWit.form x₀ (e₄_wit x₀) (cLCWit Z_f x₀ (e₄_wit x₀)) = 0 := by
      have : gWit.form x₀ (e₄_wit x₀) (cLCWit e₄_wit x₀ (Z_f x₀)) -
          gWit.form x₀ (e₄_wit x₀) (cLCWit Z_f x₀ (e₄_wit x₀)) =
          gWit.form x₀ (e₄_wit x₀) (VectorField.mlieBracket I₄ Z_f e₄_wit x₀) := by
        rw [← map_sub, htor]
      linarith
    change gWit.form x₀ (cLCWit e₄_wit x₀ (e₄_wit x₀)) (Z_f x₀) = 0
    linarith
  have hw₀ := mem_WShellOpen4_of_M x₀
  have hr₀ := rSpatial4_pos_of_WShellOpen4 hw₀
  have he₄_at : ContDiffAt ℝ (⊤ : ℕ∞) e₄_mod (x₀ : Vec4) :=
    contDiffOn_e₄_mod.contDiffAt (isOpen_WShellOpen4.mem_nhds hw₀)
  -- Helper: `(fderiv ℝ V w u) 0 = 0` whenever `(V z) 0 = 0` everywhere on `WShellOpen4`
  have hfderiv_zero_coord : ∀ (V : Vec4 → Vec4) (u : Vec4),
      (∀ z ∈ WShellOpen4, (V z) 0 = 0) →
      DifferentiableAt ℝ V (x₀ : Vec4) →
      (fderiv ℝ V (x₀ : Vec4) u) 0 = 0 := by
    intro V u hV0 hVd
    have hev0 : ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ) ∘ V) =ᶠ[𝓝 (x₀ : Vec4)]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_WShellOpen4.mem_nhds hw₀] with z hz
      exact hV0 z hz
    have hc := ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp (x₀ : Vec4)
      hVd.hasFDerivAt).fderiv
    have hconst : fderiv ℝ ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ) ∘ V) (x₀ : Vec4) = 0 := by
      rw [hev0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    have happ := DFunLike.congr_fun (hc.symm.trans hconst) u
    simpa using happ
  -- 1. `Z = basisVec4 0`
  have hZ_u : gWit.form x₀ (along cLCWit e₄_wit e₄_wit x₀) (basisVec4 0) = 0 := by
    refine hperp_Z (fun _ => basisVec4 0) (-2) contDiffOn_const
      (fun x => by rw [form_e₄_wit]; simp [basisVec4]) ?_
    change duCLM4 (VectorField.mlieBracket I₄
      (fun x : MWit => (basisVec4 0 : TangentSpace I₄ x))
      (fun x : MWit => (e₄_mod (x : Vec4) : TangentSpace I₄ x)) x₀) = 0
    rw [mlieBracket_opens_eq contDiffAt_const he₄_at, duCLM4_apply]
    have h1 : (fderiv ℝ e₄_mod (x₀ : Vec4) (basisVec4 0)) 0 = 0 :=
      hfderiv_zero_coord e₄_mod (basisVec4 0)
        (fun _ _ => by simp [e₄_mod, R_mod, joinTimeSpatial4]) (he₄_at.differentiableAt (by simp))
    have h2 : fderiv ℝ (fun _ : Vec4 => basisVec4 0) (x₀ : Vec4) = 0 :=
      fderiv_const_apply (basisVec4 0)
    simp [h1, h2]
  -- 2. `Z = R_mod`
  have hZ_R : gWit.form x₀ (along cLCWit e₄_wit e₄_wit x₀) (R_mod (x₀ : Vec4)) = 0 := by
    have hR_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_mod WShellOpen4 :=
      contDiffOn_R_mod.mono fun _ hw => rSpatial4_pos_of_WShellOpen4 hw
    have hR_at := hR_cd.contDiffAt (isOpen_WShellOpen4.mem_nhds hw₀)
    refine hperp_Z R_mod 0 hR_cd (fun x => by rw [form_e₄_wit]; simp [R_mod, joinTimeSpatial4]) ?_
    change duCLM4 (VectorField.mlieBracket I₄
      (fun x : MWit => (R_mod (x : Vec4) : TangentSpace I₄ x))
      (fun x : MWit => (e₄_mod (x : Vec4) : TangentSpace I₄ x)) x₀) = 0
    rw [mlieBracket_opens_eq hR_at he₄_at, duCLM4_apply]
    have h1 := hfderiv_zero_coord e₄_mod (R_mod (x₀ : Vec4))
      (fun _ _ => by simp [e₄_mod, R_mod, joinTimeSpatial4])
      (he₄_at.differentiableAt (by simp))
    have h2 := hfderiv_zero_coord R_mod (e₄_mod (x₀ : Vec4))
      (fun _ _ => by simp [R_mod, joinTimeSpatial4])
      (hR_at.differentiableAt (by simp))
    simp [h1, h2]
  -- 3. `Z = S_mod (fun ξ => w_sp - ⟪ξ, w_sp⟫ • ξ)` for any `w_sp : Vec3`
  have hZ_S : ∀ w_sp : Vec3,
      gWit.form x₀ (along cLCWit e₄_wit e₄_wit x₀)
        (rSpatial4 (x₀ : Vec4) •
          joinTimeSpatial4 0 (w_sp - ⟪xiSpatial4 (x₀ : Vec4), w_sp⟫ • xiSpatial4 (x₀ : Vec4))) = 0 := by
    intro w_sp
    let U_w : Vec3 → Vec3 := fun ξ => w_sp - ⟪ξ, w_sp⟫ • ξ
    have hU_cd : ContDiff ℝ (⊤ : ℕ∞) U_w := by
      have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Vec3 => ⟪ξ, w_sp⟫) := by
        have heq : (fun ξ : Vec3 => ⟪ξ, w_sp⟫) =
            fun ξ => ∑ k : Fin 3, (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ) ξ * w_sp k := by
          funext ξ; simp [PiLp.inner_apply, mul_comm]
        rw [heq]
        exact ContDiff.sum fun k _ =>
          (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.mul contDiff_const
      exact contDiff_const.sub (hinner.smul contDiff_id)
    have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S_mod U_w) WShellOpen4 := by
      have hr_sub : WShellOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
        fun _ hw => rSpatial4_pos_of_WShellOpen4 hw
      have heq : S_mod U_w = fun z : Vec4 =>
          rSpatial4 z • joinTimeSpatialCLM4 (0, U_w (xiSpatial4 z)) :=
        funext fun z => by simp [S_mod, joinTimeSpatialCLM4_apply]
      rw [heq]
      exact (contDiffOn_rSpatial4.mono hr_sub).smul
        (joinTimeSpatialCLM4.contDiff.comp_contDiffOn
          (contDiffOn_const.prodMk (hU_cd.comp_contDiffOn (contDiffOn_xiSpatial4.mono hr_sub))))
    have hS_at := hS_cd.contDiffAt (isOpen_WShellOpen4.mem_nhds hw₀)
    refine hperp_Z (S_mod U_w) 0 hS_cd (fun x => by rw [form_e₄_wit]; simp [S_mod, joinTimeSpatial4]) ?_
    change duCLM4 (VectorField.mlieBracket I₄
      (fun x : MWit => (S_mod U_w (x : Vec4) : TangentSpace I₄ x))
      (fun x : MWit => (e₄_mod (x : Vec4) : TangentSpace I₄ x)) x₀) = 0
    rw [mlieBracket_opens_eq hS_at he₄_at, duCLM4_apply]
    have h1 := hfderiv_zero_coord e₄_mod (S_mod U_w (x₀ : Vec4))
      (fun _ _ => by simp [e₄_mod, R_mod, joinTimeSpatial4])
      (he₄_at.differentiableAt (by simp))
    have h2 := hfderiv_zero_coord (S_mod U_w) (e₄_mod (x₀ : Vec4))
      (fun _ _ => by simp [S_mod, joinTimeSpatial4]) (hS_at.differentiableAt (by simp))
    simp [h1, h2]
  -- Nondegeneracy on arbitrary `X : Vec4`
  apply gWit.nondegenerate x₀
  ext X
  rw [map_zero, zero_apply]
  let w_sp := vPerpCLM4 (x₀ : Vec4) X
  have hperp_w : ⟪xiSpatial4 (x₀ : Vec4), w_sp⟫ = 0 := inner_xiSpatial4_vPerpCLM4 hr₀ X
  let Xv : Vec4 := X
  have hX_decomp : Xv = (Xv 0) • basisVec4 0 + (dvCLM4 (x₀ : Vec4) Xv) • R_mod (x₀ : Vec4) +
      (rSpatial4 (x₀ : Vec4) •
        joinTimeSpatial4 0 (w_sp - ⟪xiSpatial4 (x₀ : Vec4), w_sp⟫ • xiSpatial4 (x₀ : Vec4))) := by
    rw [hperp_w, zero_smul, sub_zero, R_mod, joinTimeSpatial4_eq_basis, joinTimeSpatial4_eq_basis]
    have hsp_X := spatialProj4_decomp hr₀ Xv
    have h0 := congrArg (fun v : Vec3 => v 0) hsp_X
    have h1 := congrArg (fun v : Vec3 => v 1) hsp_X
    have h2 := congrArg (fun v : Vec3 => v 2) hsp_X
    simp only [spatialProj4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
    change Xv 1 = dvCLM4 (x₀ : Vec4) Xv * (xiSpatial4 (x₀ : Vec4)) 0 +
      rSpatial4 (x₀ : Vec4) * w_sp 0 at h0
    change Xv 2 = dvCLM4 (x₀ : Vec4) Xv * (xiSpatial4 (x₀ : Vec4)) 1 +
      rSpatial4 (x₀ : Vec4) * w_sp 1 at h1
    change Xv 3 = dvCLM4 (x₀ : Vec4) Xv * (xiSpatial4 (x₀ : Vec4)) 2 +
      rSpatial4 (x₀ : Vec4) * w_sp 2 at h2
    ext μ
    fin_cases μ
    · simp [basisVec4]
    · simp [basisVec4]; linarith [h0]
    · simp [basisVec4]; linarith [h1]
    · simp [basisVec4]; linarith [h2]
  change gWit.form x₀ (along cLCWit e₄_wit e₄_wit x₀) Xv = 0
  conv_lhs => rw [hX_decomp]
  simp only [map_add, map_smul, smul_eq_mul, hZ_u, hZ_R, hZ_S w_sp, mul_zero, add_zero]

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
