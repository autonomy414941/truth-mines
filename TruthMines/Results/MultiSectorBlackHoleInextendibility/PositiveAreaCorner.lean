module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.SubBallisticContracting
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalCollarChart
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.UnderGraphComponentBoundary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Exit-Measure Vanishing at Positive-Area Double-Null Corners

Proves Part 2 of `Claim.multisector_black_hole_w1s_inextendibility`:
- `volume_positiveAreaCornerExitSet4_eq_zero`: For every `(1 : ℝ≥0∞) ≤ s` (including `s = 1`),
  every `P : PositiveAreaDoubleNullCorner4 g T h_S2`, every proper `C⁰ ∩ W^{1,s}_loc` extension
  `(M_ext, g_ext, ι)`, and every adapted Lipschitz under-graph future boundary chart
  `B : UnderGraphBoundaryChart4 g T g_ext ι`,
  `volume (positiveAreaCornerExitSet4 B P) = 0`.

Generalizes the spherically symmetric positive-radius double-null corner exclusion of **Y. Li**
(`hexagon:2612.01235v1`, Lemma 2.11, which relied on three `SO(3)` Killing fields) to arbitrary
four-dimensional symmetry-free curved incoming-shift `b_v dv` metrics via `[L, L] = 0` frame
Koszul cancellation without `∂_v b_v` assumptions, AM–GM transverse velocity control, and `O(ε²)`
versus `Ω(ε)` intrinsic four-volume comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ### 1. Maximal-Atlas 4D Corner Charts and Double-Null Metric Matrix -/

section CornerChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
  {h_S2 : PseudoRiemannianMetric I₂ S2}

/-- Local 4D coordinate chart `(u, v, y⁰, y¹)` on `P.collarSet ∩ P.ϑ_coord ⁻¹' (P.e_chart i).source`
induced by the `i`-th sphere chart `P.e_chart i` on `S2`. -/
def cornerCollarChart4 (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts) :
    OpenPartialHomeomorph M Vec4 where
  toFun q := mkCollarVec4 (P.u_coord q) (P.v_coord q) (P.e_chart i (P.ϑ_coord q))
  invFun z := P.Φ (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
  source := {q ∈ P.collarSet | P.ϑ_coord q ∈ (P.e_chart i).source}
  target := {z : Vec4 |
    z 0 ∈ Set.Ioo P.u_min P.u_f ∧
    z 1 ∈ Set.Ioo (-P.δ₀) 0 ∧
    angProj4 z ∈ (P.e_chart i).target}
  map_source' := by
    rintro q ⟨hq_col, hq_ϑ⟩
    obtain ⟨hu, hv, _⟩ := P.hΦ_right_inv q hq_col
    exact ⟨hu, hv, by simp [(P.e_chart i).map_source hq_ϑ]⟩
  map_target' := by
    rintro z ⟨hz0, hz1, hzy⟩
    have hmem := P.hΦ_mem (z 0) hz0 (z 1) hz1 ((P.e_chart i).symm (angProj4 z))
    have hleft := P.hΦ_left_inv (z 0) hz0 (z 1) hz1 ((P.e_chart i).symm (angProj4 z))
    exact ⟨hmem, by rw [hleft.2.2]; exact (P.e_chart i).map_target hzy⟩
  left_inv' := by
    rintro q ⟨hq_col, hq_ϑ⟩
    dsimp
    rw [angProj4_mkCollarVec4, (P.e_chart i).left_inv hq_ϑ]
    exact (P.hΦ_right_inv q hq_col).2.2
  right_inv' := by
    rintro z ⟨hz0, hz1, hzy⟩
    dsimp
    have hleft := P.hΦ_left_inv (z 0) hz0 (z 1) hz1 ((P.e_chart i).symm (angProj4 z))
    rw [hleft.1, hleft.2.1, hleft.2.2, (P.e_chart i).right_inv hzy, mkCollarVec4_eta]
  open_source :=
    P.hϑ_smooth.continuousOn.isOpen_inter_preimage P.hcollar_open (P.e_chart i).open_source
  open_target := by
    have h0 : IsOpen {z : Vec4 | z 0 ∈ Set.Ioo P.u_min P.u_f} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4) : _ →L[ℝ] ℝ).continuous
    have h1 : IsOpen {z : Vec4 | z 1 ∈ Set.Ioo (-P.δ₀) 0} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 4) : _ →L[ℝ] ℝ).continuous
    have h2 : IsOpen {z : Vec4 | angProj4 z ∈ (P.e_chart i).target} :=
      (P.e_chart i).open_target.preimage continuous_angProj4
    exact h0.inter (h1.inter h2)
  continuousOn_toFun := by
    intro q ⟨hq_col, hq_ϑ⟩
    have hcol_nhds : P.collarSet ∈ 𝓝 q := P.hcollar_open.mem_nhds hq_col
    have hu : ContinuousAt P.u_coord q := P.hu_smooth.continuousOn.continuousAt hcol_nhds
    have hv : ContinuousAt P.v_coord q := P.hv_smooth.continuousOn.continuousAt hcol_nhds
    have hϑ : ContinuousAt P.ϑ_coord q := P.hϑ_smooth.continuousOn.continuousAt hcol_nhds
    have he : ContinuousAt (P.e_chart i) (P.ϑ_coord q) :=
      (P.e_chart i).continuousOn.continuousAt ((P.e_chart i).open_source.mem_nhds hq_ϑ)
    exact (contDiff_mkCollarVec4.continuous.continuousAt.comp
      (hu.prodMk (hv.prodMk (he.comp hϑ)))).continuousWithinAt
  continuousOn_invFun := by
    intro z ⟨hz0, hz1, hzy⟩
    let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo P.u_min P.u_f ∧ uv 1 ∈ Set.Ioo (-P.δ₀) 0}
    have hU_uv_open : IsOpen U_uv :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
    have huv_mem : uvProj4 z ∈ U_uv := ⟨hz0, hz1⟩
    have he_symm : ContinuousAt (P.e_chart i).symm (angProj4 z) :=
      (P.e_chart i).continuousOn_symm.continuousAt ((P.e_chart i).open_target.mem_nhds hzy)
    have hpair : ContinuousAt
        (fun z' : Vec4 => (uvProj4 z', (P.e_chart i).symm (angProj4 z'))) z :=
      contDiff_uvProj4.continuous.continuousAt.prodMk
        (he_symm.comp continuous_angProj4.continuousAt)
    have hΦ_at : ContinuousAt (fun p : Vec2 × S2 => P.Φ (p.1 0) (p.1 1) p.2)
        (uvProj4 z, (P.e_chart i).symm (angProj4 z)) :=
      P.hΦ_smooth.continuousOn.continuousAt
        ((hU_uv_open.prod isOpen_univ).mem_nhds ⟨huv_mem, trivial⟩)
    have hcomp : ContinuousAt
        ((fun p : Vec2 × S2 => P.Φ (p.1 0) (p.1 1) p.2) ∘
          (fun z' : Vec4 => (uvProj4 z', (P.e_chart i).symm (angProj4 z')))) z :=
      ContinuousAt.comp (g := fun p : Vec2 × S2 => P.Φ (p.1 0) (p.1 1) p.2) hΦ_at hpair
    exact (hcomp.congr (Eventually.of_forall fun z' => by simp [uvProj4])).continuousWithinAt

lemma cornerCollarChart4_mem_maximalAtlas
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts) :
    cornerCollarChart4 P i ∈ IsManifold.maximalAtlas I₄ ∞ M := by
  let c := cornerCollarChart4 P i
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c ?_ ?_
  · intro q ⟨hq_col, hq_ϑ⟩
    have hcol_nhds : P.collarSet ∈ 𝓝 q := P.hcollar_open.mem_nhds hq_col
    have hu : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ P.u_coord q := P.hu_smooth.contMDiffAt hcol_nhds
    have hv : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ P.v_coord q := P.hv_smooth.contMDiffAt hcol_nhds
    have hϑ : ContMDiffAt I₄ I₂ ∞ P.ϑ_coord q := P.hϑ_smooth.contMDiffAt hcol_nhds
    have he : ContMDiffAt I₂ I₂ ∞ (P.e_chart i) (P.ϑ_coord q) :=
      contMDiffAt_of_mem_maximalAtlas (P.he_atlas i) hq_ϑ
    have hy : ContMDiffAt I₄ I₂ ∞ (fun q' => P.e_chart i (P.ϑ_coord q')) q := he.comp q hϑ
    have h0 : ContMDiffAt I₄ I₄ ∞ (fun q' => P.u_coord q' • basisVec4 0) q :=
      hu.smul contMDiffAt_const
    have h1 : ContMDiffAt I₄ I₄ ∞ (fun q' => P.v_coord q' • basisVec4 1) q :=
      hv.smul contMDiffAt_const
    have hy0 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => P.e_chart i (P.ϑ_coord q') 0) q :=
      ((EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp q hy
    have hy1 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => P.e_chart i (P.ϑ_coord q') 1) q :=
      ((EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp q hy
    have h2 : ContMDiffAt I₄ I₄ ∞ (fun q' => P.e_chart i (P.ϑ_coord q') 0 • basisVec4 2) q :=
      hy0.smul contMDiffAt_const
    have h3 : ContMDiffAt I₄ I₄ ∞ (fun q' => P.e_chart i (P.ϑ_coord q') 1 • basisVec4 3) q :=
      hy1.smul contMDiffAt_const
    have hsum := ((h0.add h1).add h2).add h3
    have heq : (c : M → Vec4) = fun q' =>
        P.u_coord q' • basisVec4 0 + P.v_coord q' • basisVec4 1 +
        P.e_chart i (P.ϑ_coord q') 0 • basisVec4 2 +
        P.e_chart i (P.ϑ_coord q') 1 • basisVec4 3 := by
      ext q' μ; fin_cases μ <;> simp [c, cornerCollarChart4, mkCollarVec4, mkVec4, basisVec4_apply]
    rw [heq]
    exact hsum.contMDiffWithinAt
  · intro z ⟨hz0, hz1, hzy⟩
    let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo P.u_min P.u_f ∧ uv 1 ∈ Set.Ioo (-P.δ₀) 0}
    have hU_uv_open : IsOpen U_uv :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
    have huv_mem : uvProj4 z ∈ U_uv := ⟨hz0, hz1⟩
    have huv_cm : ContMDiffAt I₄ I₂ ∞ uvProj4 z :=
      contDiff_uvProj4.contMDiff.contMDiffAt
    have hang_cm : ContMDiffAt I₄ I₂ ∞ angProj4 z :=
      contDiff_angProj4.contMDiff.contMDiffAt
    have hsymm_cm : ContMDiffAt I₂ I₂ ∞ (P.e_chart i).symm (angProj4 z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (P.he_atlas i) hzy
    have hpair_cm : ContMDiffAt I₄ (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) ∞
        (fun z' : Vec4 => (uvProj4 z', (P.e_chart i).symm (angProj4 z'))) z :=
      huv_cm.prodMk (hsymm_cm.comp z hang_cm)
    have hΦ_cm : ContMDiffAt (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) I₄ ∞
        (fun p : Vec2 × S2 => P.Φ (p.1 0) (p.1 1) p.2)
        (uvProj4 z, (P.e_chart i).symm (angProj4 z)) :=
      P.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds ⟨huv_mem, trivial⟩)
    exact (hΦ_cm.comp z hpair_cm).contMDiffWithinAt

def Ω_corner (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts) (z : Vec4) : ℝ :=
  P.Ω_sq (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))

def bv_corner (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts) (z : Vec4) : Vec2 :=
  mfderiv I₂ I₂ (P.e_chart i) ((P.e_chart i).symm (angProj4 z))
    (P.b_v (z 0) (z 1) ((P.e_chart i).symm (angProj4 z)))

def γ_corner (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    (z : Vec4) (A B : Fin 2) : ℝ :=
  let dsymm := mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z)
  P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
    (dsymm (EuclideanSpace.single A (1 : ℝ)))
    (dsymm (EuclideanSpace.single B (1 : ℝ)))

def G_corner (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  sphericalDoubleNullMat4 (Ω_corner P i z) (γ_corner P i z) (bv_corner P i z)

end CornerChart

section CornerChartFields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
  {h_S2 : PseudoRiemannianMetric I₂ S2}

private lemma curveVelocity_eq_atlasField_of_corner_ray
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {σ : ℝ → M} {t₀ : ℝ} {w : Vec4}
    (hσ_mem : σ t₀ ∈ c.source)
    (hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ t₀)
    (hray : (fun t => c (σ t)) =ᶠ[𝓝 t₀] fun t => c (σ t₀) + (t - t₀) • w) :
    curveVelocity (I := I₄) σ t₀ = AtlasChart.field c w (σ t₀) := by
  have hc_md : MDifferentiableAt I₄ I₄ c (σ t₀) :=
    (contMDiffAt_of_mem_maximalAtlas hc hσ_mem).mdifferentiableAt (by simp)
  have hpush_vel : mfderiv I₄ I₄ c (σ t₀) (curveVelocity (I := I₄) σ t₀) = w := by
    unfold curveVelocity
    let one_t : TangentSpace 𝓘(ℝ, ℝ) t₀ := (1 : ℝ)
    have hcomp := mfderiv_comp t₀ hc_md hσ_md
    have happ := congrArg (fun L => L one_t) hcomp
    change mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ σ) t₀ one_t =
      mfderiv I₄ I₄ c (σ t₀) (mfderiv 𝓘(ℝ, ℝ) I₄ σ t₀ (1 : ℝ)) at happ
    rw [← happ]
    have hray' : (c ∘ σ) =ᶠ[𝓝 t₀] fun t => c (σ t₀) + (t - t₀) • w := hray
    rw [hray'.mfderiv_eq, mfderiv_eq_fderiv]
    have hfd : HasFDerivAt (fun t : ℝ => c (σ t₀) + (t - t₀) • w)
        (ContinuousLinearMap.toSpanSingleton ℝ w) t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const w).hasFDerivAt.const_add (c (σ t₀))
    change fderiv ℝ (fun t : ℝ => c (σ t₀) + (t - t₀) • w) t₀ (1 : ℝ) = w
    rw [hfd.fderiv]; simp
  have hpush_fld : mfderiv I₄ I₄ c (σ t₀) (AtlasChart.field c w (σ t₀)) = w :=
    AtlasChart.push_field c hc w hσ_mem
  exact (AtlasChart.deriv_invertible c hc hσ_mem).injective (hpush_vel.trans hpush_fld.symm)

lemma cornerCollarChart4_mem_source_of_Φ
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo P.u_min P.u_f) (hv : v ∈ Set.Ioo (-P.δ₀) 0)
    (hϑ : ϑ ∈ (P.e_chart i).source) :
    P.Φ u v ϑ ∈ (cornerCollarChart4 P i).source :=
  ⟨P.hΦ_mem u hu v hv ϑ, by rw [(P.hΦ_left_inv u hu v hv ϑ).2.2]; exact hϑ⟩

lemma cornerCollarChart4_apply_Φ
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo P.u_min P.u_f) (hv : v ∈ Set.Ioo (-P.δ₀) 0) :
    cornerCollarChart4 P i (P.Φ u v ϑ) = mkCollarVec4 u v (P.e_chart i ϑ) := by
  obtain ⟨h1, h2, h3⟩ := P.hΦ_left_inv u hu v hv ϑ
  simp [cornerCollarChart4, h1, h2, h3]

lemma corner_e_chart_mdifferentiable
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts) :
    (P.e_chart i).MDifferentiable I₂ I₂ :=
  ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas (P.he_atlas i) hq).mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt,
   fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas (P.he_atlas i) hy).mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt⟩

lemma cornerCollarChart4_field_zero
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo P.u_min P.u_f) (hv : v ∈ Set.Ioo (-P.δ₀) 0)
    (hϑ : ϑ ∈ (P.e_chart i).source) :
    AtlasChart.field (cornerCollarChart4 P i) (basisVec4 0) (P.Φ u v ϑ) =
      curveVelocity (I := I₄) (fun s => P.Φ s v ϑ) u := by
  let c := cornerCollarChart4 P i
  have hc := cornerCollarChart4_mem_maximalAtlas P i
  have hq : P.Φ u v ϑ ∈ c.source := cornerCollarChart4_mem_source_of_Φ P i hu hv hϑ
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo P.u_min P.u_f ∧ uv 1 ∈ Set.Ioo (-P.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  have hcurve_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s : ℝ => P.Φ s v ϑ) u := by
    let p_map : ℝ → Vec2 × S2 := fun s =>
      (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
       v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ϑ)
    have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) ∞ p_map u :=
      ContMDiffAt.prodMk
        (((contDiff_id.smul contDiff_const).add contDiff_const).contMDiff.contMDiffAt)
        contMDiffAt_const
    have hp_mem : p_map u ∈ U_uv ×ˢ Set.univ := ⟨⟨by simp [p_map, hu], by simp [p_map, hv]⟩, trivial⟩
    have hΦ_at := P.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
    exact (hΦ_at.comp u hp_cm).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [p_map])
  symm
  refine curveVelocity_eq_atlasField_of_corner_ray c hc hq (hcurve_cm.mdifferentiableAt (by simp)) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
  rw [cornerCollarChart4_apply_Φ P i hs hv, cornerCollarChart4_apply_Φ P i hu hv]
  ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]

lemma cornerCollarChart4_field_one
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo P.u_min P.u_f) (hv : v ∈ Set.Ioo (-P.δ₀) 0)
    (hϑ : ϑ ∈ (P.e_chart i).source) :
    AtlasChart.field (cornerCollarChart4 P i) (basisVec4 1) (P.Φ u v ϑ) =
      curveVelocity (I := I₄) (fun s => P.Φ u s ϑ) v := by
  let c := cornerCollarChart4 P i
  have hc := cornerCollarChart4_mem_maximalAtlas P i
  have hq : P.Φ u v ϑ ∈ c.source := cornerCollarChart4_mem_source_of_Φ P i hu hv hϑ
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo P.u_min P.u_f ∧ uv 1 ∈ Set.Ioo (-P.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  have hcurve_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s : ℝ => P.Φ u s ϑ) v := by
    let p_map : ℝ → Vec2 × S2 := fun s =>
      (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
       s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ϑ)
    have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) ∞ p_map v :=
      ContMDiffAt.prodMk
        ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)
        contMDiffAt_const
    have hp_mem : p_map v ∈ U_uv ×ˢ Set.univ := ⟨⟨by simp [p_map, hu], by simp [p_map, hv]⟩, trivial⟩
    have hΦ_at := P.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
    exact (hΦ_at.comp v hp_cm).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [p_map])
  symm
  refine curveVelocity_eq_atlasField_of_corner_ray c hc hq (hcurve_cm.mdifferentiableAt (by simp)) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
  rw [cornerCollarChart4_apply_Φ P i hu hs, cornerCollarChart4_apply_Φ P i hu hv]
  ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]

lemma cornerCollarChart4_field_ang
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo P.u_min P.u_f) (hv : v ∈ Set.Ioo (-P.δ₀) 0)
    (hϑ : ϑ ∈ (P.e_chart i).source) (A : Fin 2) :
    AtlasChart.field (cornerCollarChart4 P i) (basisVec4 (angIdx4 A)) (P.Φ u v ϑ) =
      mfderiv I₂ I₄ (fun z => P.Φ u v z) ϑ
        (mfderiv I₂ I₂ (P.e_chart i).symm (P.e_chart i ϑ)
          (EuclideanSpace.single A (1 : ℝ))) := by
  let c := cornerCollarChart4 P i
  have hc := cornerCollarChart4_mem_maximalAtlas P i
  let y := P.e_chart i ϑ
  have hy : y ∈ (P.e_chart i).target := (P.e_chart i).map_source hϑ
  let eA : Vec2 := EuclideanSpace.single A (1 : ℝ)
  let τ : ℝ → Vec2 := fun s => y + s • eA
  have hτ_cm : ContDiff ℝ (⊤ : ℕ∞) τ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hτ0 : τ 0 = y := by simp [τ]
  let σ_S2 : ℝ → S2 := fun s => (P.e_chart i).symm (τ s)
  have hσ_S2_0 : σ_S2 0 = ϑ := by dsimp [σ_S2]; rw [hτ0, (P.e_chart i).left_inv hϑ]
  have hsymm_cm : ContMDiffAt I₂ I₂ ∞ (P.e_chart i).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (P.he_atlas i) hy
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo P.u_min P.u_f ∧ uv 1 ∈ Set.Ioo (-P.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  have hΦ_z_cm : ContMDiff I₂ I₄ ∞ (fun z : S2 => P.Φ u v z) := by
    intro z
    let uv0 : Vec2 :=
      u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have huv0 : uv0 ∈ U_uv := ⟨by simpa [uv0] using hu, by simpa [uv0] using hv⟩
    have hpair_z : ContMDiffAt I₂ (ModelWithCorners.prod I₂ I₂) ∞
        (fun w : S2 => (uv0, w)) z :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have hΦ_at : ContMDiffAt (ModelWithCorners.prod I₂ I₂) I₄ ∞
        (fun p : Vec2 × S2 => P.Φ (p.1 0) (p.1 1) p.2) (uv0, z) :=
      P.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds ⟨huv0, trivial⟩)
    exact (hΦ_at.comp z hpair_z).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [uv0])
  let σ : ℝ → M := fun s => P.Φ u v (σ_S2 s)
  have hσ0 : σ 0 = P.Φ u v ϑ := by dsimp [σ]; rw [hσ_S2_0]
  have hσ_S2_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ σ_S2 0 :=
    ((hτ0 ▸ hsymm_cm).mdifferentiableAt (by simp)).comp 0
      (hτ_cm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ 0 :=
    ((hΦ_z_cm (σ_S2 0)).mdifferentiableAt (by simp)).comp 0 hσ_S2_md
  have hq : σ 0 ∈ c.source := by rw [hσ0]; exact cornerCollarChart4_mem_source_of_Φ P i hu hv hϑ
  have hray : (fun s => c (σ s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => c (σ 0) + (s - 0) • basisVec4 (angIdx4 A) := by
    have hpre : τ ⁻¹' (P.e_chart i).target ∈ 𝓝 (0 : ℝ) :=
      hτ_cm.continuous.continuousAt (by rw [hτ0]; exact (P.e_chart i).open_target.mem_nhds hy)
    filter_upwards [hpre] with s hs
    have h0_eq : c (σ 0) = mkCollarVec4 u v y := by rw [hσ0, cornerCollarChart4_apply_Φ P i hu hv]
    have hs_eq : c (σ s) = mkCollarVec4 u v (τ s) := by
      dsimp [σ, σ_S2]; rw [cornerCollarChart4_apply_Φ P i hu hv, (P.e_chart i).right_inv hs]
    rw [hs_eq, h0_eq]
    ext μ; fin_cases A <;> fin_cases μ <;>
      simp [τ, eA, angIdx4, mkCollarVec4, mkVec4, basisVec4_apply]
  have hvel_eq := curveVelocity_eq_atlasField_of_corner_ray c hc hq hσ_md hray
  rw [hσ0] at hvel_eq
  rw [← hvel_eq]
  unfold curveVelocity
  let one0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hc1 : mfderiv 𝓘(ℝ, ℝ) I₄ σ 0 one0 =
      mfderiv I₂ I₄ (fun z => P.Φ u v z) (σ_S2 0) (mfderiv 𝓘(ℝ, ℝ) I₂ σ_S2 0 one0) :=
    congrArg (fun L => L one0)
      (mfderiv_comp (0 : ℝ) ((hΦ_z_cm (σ_S2 0)).mdifferentiableAt (by simp)) hσ_S2_md)
  have hc2 : mfderiv 𝓘(ℝ, ℝ) I₂ σ_S2 0 one0 =
      mfderiv I₂ I₂ (P.e_chart i).symm y eA := by
    have h1 : MDifferentiableAt I₂ I₂ (P.e_chart i).symm (τ 0) :=
      (hτ0 ▸ hsymm_cm).mdifferentiableAt (by simp)
    have happ := congrArg (fun L => L one0)
      (mfderiv_comp (0 : ℝ) h1 (hτ_cm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)))
    change mfderiv 𝓘(ℝ, ℝ) I₂ σ_S2 0 one0 =
      mfderiv I₂ I₂ (P.e_chart i).symm (τ 0) (mfderiv 𝓘(ℝ, ℝ) I₂ τ 0 one0) at happ
    have hτ_d : mfderiv 𝓘(ℝ, ℝ) I₂ τ 0 one0 = (eA : TangentSpace I₂ (τ 0)) := by
      rw [mfderiv_eq_fderiv]
      have hfd : HasFDerivAt τ (ContinuousLinearMap.toSpanSingleton ℝ eA) 0 := by
        simpa [τ] using (((hasDerivAt_id (0 : ℝ)).smul_const eA).hasFDerivAt).const_add y
      change fderiv ℝ τ 0 (1 : ℝ) = eA
      rw [hfd.fderiv]; simp
    rw [hτ_d] at happ; rw [happ]
    have hmf_eq : (mfderiv I₂ I₂ (P.e_chart i).symm (τ 0) : Vec2 →L[ℝ] Vec2) =
        (mfderiv I₂ I₂ (P.e_chart i).symm y : Vec2 →L[ℝ] Vec2) := by rw [hτ0]
    exact congrArg (fun L : Vec2 →L[ℝ] Vec2 => L eA) hmf_eq
  rw [hc1, hc2]
  have hmf_congr : (mfderiv I₂ I₄ (fun z => P.Φ u v z) (σ_S2 0) : Vec2 →L[ℝ] Vec4) =
      (mfderiv I₂ I₄ (fun z => P.Φ u v z) ϑ : Vec2 →L[ℝ] Vec4) := by rw [hσ_S2_0]
  exact congrArg (fun L : Vec2 →L[ℝ] Vec4 => L (mfderiv I₂ I₂ (P.e_chart i).symm y eA)) hmf_congr

/-- Exact coordinate Gram matrix formula `chartGram g (cornerCollarChart4 P i) z = G_corner P i z`
on `(cornerCollarChart4 P i).target`. -/
lemma chartGram_cornerCollarChart4
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) (i : Fin P.k_charts)
    {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    G_corner P i z = chartGram g.toPseudoRiemannianMetric (cornerCollarChart4 P i) z := by
  ext μ ν
  rw [chartGram_eq_field_gram4 g (cornerCollarChart4_mem_maximalAtlas P i) hz]
  symm
  rcases hz with ⟨hz0, hz1, hzy⟩
  let u := z 0
  let v := z 1
  let y := angProj4 z
  let ϑ := (P.e_chart i).symm y
  have hϑ_src : ϑ ∈ (P.e_chart i).source := (P.e_chart i).map_target hzy
  have hy_eq : P.e_chart i ϑ = y := (P.e_chart i).right_inv hzy
  let c := cornerCollarChart4 P i
  have hsymm_q : c.symm z = P.Φ u v ϑ := rfl
  have hf0 := cornerCollarChart4_field_zero P i hz0 hz1 hϑ_src
  have hf1 := cornerCollarChart4_field_one P i hz0 hz1 hϑ_src
  let dsymm := mfderiv I₂ I₂ (P.e_chart i).symm y
  let ι_tan := mfderiv I₂ I₄ (fun w => P.Φ u v w) ϑ
  have hf_ang : ∀ A : Fin 2,
      AtlasChart.field c (basisVec4 (angIdx4 A)) (P.Φ u v ϑ) =
        ι_tan (dsymm (EuclideanSpace.single A (1 : ℝ))) := by
    intro A; have h := cornerCollarChart4_field_ang P i hz0 hz1 hϑ_src A; rwa [hy_eq] at h
  have hbv_decomp : P.b_v u v ϑ =
      (bv_corner P i z 0) • dsymm (EuclideanSpace.single 0 (1 : ℝ)) +
      (bv_corner P i z 1) • dsymm (EuclideanSpace.single 1 (1 : ℝ)) := by
    have hinv_comp : dsymm (bv_corner P i z) = P.b_v u v ϑ := by
      have h := congrArg (fun L => L (P.b_v u v ϑ))
        ((corner_e_chart_mdifferentiable P i).symm_comp_deriv hϑ_src)
      have hmf_eq : (mfderiv I₂ I₂ (P.e_chart i).symm (P.e_chart i ϑ) : Vec2 →L[ℝ] Vec2) =
          (dsymm : Vec2 →L[ℝ] Vec2) := by dsimp [dsymm]; rw [hy_eq]
      exact (congrArg (fun L : Vec2 →L[ℝ] Vec2 => L (bv_corner P i z)) hmf_eq.symm).trans h
    have hvec2 : bv_corner P i z =
        (bv_corner P i z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (bv_corner P i z 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext A; fin_cases A <;> simp
    calc P.b_v u v ϑ = dsymm (bv_corner P i z) := hinv_comp.symm
      _ = (bv_corner P i z 0) • dsymm (EuclideanSpace.single 0 (1 : ℝ)) +
          (bv_corner P i z 1) • dsymm (EuclideanSpace.single 1 (1 : ℝ)) := by
        conv_lhs => rw [hvec2]; simp [map_add, map_smul]
  obtain ⟨hdu2, hLL, hduL, h_orth, h_scr⟩ := P.hmetric u hz0 v hz1 ϑ
  let du_vec := curveVelocity (I := I₄) (fun s => P.Φ s v ϑ) u
  let dv_vec := curveVelocity (I := I₄) (fun s => P.Φ u s ϑ) v
  let w0 := dsymm (EuclideanSpace.single 0 (1 : ℝ))
  let w1 := dsymm (EuclideanSpace.single 1 (1 : ℝ))
  let b0 := bv_corner P i z 0
  let b1 := bv_corner P i z 1
  have hdv_eq : dv_vec = (dv_vec + ι_tan (P.b_v u v ϑ)) - b0 • ι_tan w0 - b1 • ι_tan w1 := by
    rw [hbv_decomp, map_add, map_smul, map_smul]; abel
  have hf2 : AtlasChart.field c (basisVec4 2) (P.Φ u v ϑ) = ι_tan w0 := hf_ang 0
  have hf3 : AtlasChart.field c (basisVec4 3) (P.Φ u v ϑ) = ι_tan w1 := hf_ang 1
  have hγ00 : γ_corner P i z 0 0 = P.γ_screen u v ϑ w0 w0 := rfl
  have hγ01 : γ_corner P i z 0 1 = P.γ_screen u v ϑ w0 w1 := rfl
  have hγ10 : γ_corner P i z 1 0 = P.γ_screen u v ϑ w1 w0 := rfl
  have hγ11 : γ_corner P i z 1 1 = P.γ_screen u v ϑ w1 w1 := rfl
  have hLdu : g.form (P.Φ u v ϑ) (dv_vec + ι_tan (P.b_v u v ϑ)) du_vec = -2 * P.Ω_sq u v ϑ := by
    rw [g.symmetric]; exact hduL
  have horth_u0 : g.form (P.Φ u v ϑ) du_vec (ι_tan w0) = 0 := (h_orth w0).1
  have horth_u1 : g.form (P.Φ u v ϑ) du_vec (ι_tan w1) = 0 := (h_orth w1).1
  have horth_0u : g.form (P.Φ u v ϑ) (ι_tan w0) du_vec = 0 := by rw [g.symmetric]; exact horth_u0
  have horth_1u : g.form (P.Φ u v ϑ) (ι_tan w1) du_vec = 0 := by rw [g.symmetric]; exact horth_u1
  have horth_L0 : g.form (P.Φ u v ϑ) (dv_vec + ι_tan (P.b_v u v ϑ)) (ι_tan w0) = 0 := (h_orth w0).2
  have horth_L1 : g.form (P.Φ u v ϑ) (dv_vec + ι_tan (P.b_v u v ϑ)) (ι_tan w1) = 0 := (h_orth w1).2
  have horth_0L : g.form (P.Φ u v ϑ) (ι_tan w0) (dv_vec + ι_tan (P.b_v u v ϑ)) = 0 := by
    rw [g.symmetric]; exact horth_L0
  have horth_1L : g.form (P.Φ u v ϑ) (ι_tan w1) (dv_vec + ι_tan (P.b_v u v ϑ)) = 0 := by
    rw [g.symmetric]; exact horth_L1
  have hf0' : AtlasChart.field c (basisVec4 0) (P.Φ u v ϑ) = du_vec := hf0
  have hf1' : AtlasChart.field c (basisVec4 1) (P.Φ u v ϑ) = dv_vec := hf1
  have h_scr' : ∀ a b : TangentSpace I₂ ϑ,
      g.form (P.Φ u v ϑ) (ι_tan a) (ι_tan b) = P.γ_screen u v ϑ a b := h_scr
  have hLL' : g.form (P.Φ u v ϑ) (dv_vec + ι_tan (P.b_v u v ϑ))
      (dv_vec + ι_tan (P.b_v u v ϑ)) = 0 := hLL
  have hduL' : g.form (P.Φ u v ϑ) du_vec (dv_vec + ι_tan (P.b_v u v ϑ)) =
      -2 * P.Ω_sq u v ϑ := hduL
  have hdu2' : g.form (P.Φ u v ϑ) du_vec du_vec = 0 := hdu2
  dsimp only [c] at hf0' hf1' hf2 hf3
  rw [hsymm_q]; dsimp [G_corner]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
      hf0', hf1', hf2, hf3, sphericalDoubleNullMat4_zero_zero,
      sphericalDoubleNullMat4_zero_one, sphericalDoubleNullMat4_one_zero,
      sphericalDoubleNullMat4_zero_two, sphericalDoubleNullMat4_zero_three,
      sphericalDoubleNullMat4_two_zero, sphericalDoubleNullMat4_three_zero]
    try exact hdu2'
    try exact horth_u0
    try exact horth_u1
    try exact horth_0u
    try exact horth_1u
    try (rw [h_scr', show (2 : Fin 4) = angIdx4 0 from rfl,
      sphericalDoubleNullMat4_ang, ← hγ00])
    try (rw [h_scr', show (2 : Fin 4) = angIdx4 0 from rfl,
      show (3 : Fin 4) = angIdx4 1 from rfl, sphericalDoubleNullMat4_ang, ← hγ01])
    try (rw [h_scr', show (3 : Fin 4) = angIdx4 1 from rfl,
      show (2 : Fin 4) = angIdx4 0 from rfl, sphericalDoubleNullMat4_ang, ← hγ10])
    try (rw [h_scr', show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_ang, ← hγ11])
    try (
      rw [hdv_eq]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hLL', hLdu, hduL', horth_L0, horth_L1, horth_0L, horth_1L,
        horth_u0, horth_u1, horth_0u, horth_1u, h_scr',
        ← hγ00, ← hγ01, ← hγ10, ← hγ11,
        sphericalDoubleNullMat4_one_one,
        show (2 : Fin 4) = angIdx4 0 from rfl,
        show (3 : Fin 4) = angIdx4 1 from rfl,
        sphericalDoubleNullMat4_one_ang, sphericalDoubleNullMat4_ang_one,
        Fin.sum_univ_two, Ω_corner]
      dsimp [u, v, y, ϑ, b0, b1]
      ring)

end CornerChartFields
