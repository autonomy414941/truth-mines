module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Causality
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.TorusQuotient
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Exponential
public import TruthMines.Core.Geometry.Lorentzian.MGHD.IsometryRigidity
public import TruthMines.Core.Geometry.Lorentzian.MetricIsometryNaturality
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Exterior Geometry, Symmetry Flows, and Induced Metrics (Seam C1)

Establishes foundational manifold-level properties of an arbitrary
`S : SmoothVacuumBlackHoleExterior`:
1. Openness of `S.exterior` and `regularExterior S`, inclusion `S.endRegion ⊆ S.exterior`,
   and preservation of `S.timeOrient`, chronology, causality, `S.exterior`, `frontier S.exterior`,
   and `Set.range S.horizonEmb` under `S.stationFlow` and `S.axialFlow`.
2. Smoothness (`C^∞`) and pairwise Lie-bracket commutation of the Killing fields
   `S.T`, `S.Φ₁`, `S.Φ₂`.
3. Smooth pullback Riemannian `PseudoRiemannianMetric` structures `gSlice` on `S.SliceInt`
   and `gH` on `S.H`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Set Topology
open scoped Classical ContDiff Manifold Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Openness, Flows, and Asymptotic End Inclusion -/

theorem isOpen_exterior (S : SmoothVacuumBlackHoleExterior) : IsOpen S.exterior :=
  (S.timeOrient.isOpen_chronologicalPast S.endRegion).inter
    (S.timeOrient.isOpen_chronologicalFuture S.endRegion)

theorem spatialRadius_timeShift5 (s : ℝ) (x : Coord5) :
    spatialRadius (timeShift5 s x) = spatialRadius x := by
  unfold spatialRadius timeShift5
  congr 1
  simp

theorem spatialRadius_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) :
    spatialRadius (axialRot5 θ₁ θ₂ x) = spatialRadius x := by
  unfold spatialRadius axialRot5
  congr 1
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  simp only [Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]

theorem stationFlow_neg_cancel (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    S.stationFlow (-s) (S.stationFlow s p) = p := by
  rw [← S.station_add, neg_add_cancel, S.station_zero]

theorem stationFlow_cancel_neg (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    S.stationFlow s (S.stationFlow (-s) p) = p := by
  rw [← S.station_add, add_neg_cancel, S.station_zero]

theorem axialFlow_neg_cancel (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    S.axialFlow (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) = p := by
  rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero]

theorem axialFlow_cancel_neg (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    S.axialFlow θ₁ θ₂ (S.axialFlow (-θ₁) (-θ₂) p) = p := by
  rw [← S.axial_add, add_neg_cancel, add_neg_cancel, S.axial_zero]

private theorem heq_of_eq_rec {α : Type*} {a b : α} {motive : (x : α) → a = x → Type}
    (x : motive a rfl) (h : a = b) : HEq (@Eq.rec α a motive x b h) x := by
  cases h; rfl

private theorem transport_vec_coe_symm
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    {p q : B} (h : q = p) (v : TangentSpace 𝓘(ℝ, EB) p) :
    @Eq EB (h ▸ v : TangentSpace 𝓘(ℝ, EB) q) v := by
  subst h; rfl

private theorem transport_clm_apply
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    {p q r : B} (h : r = q)
    (L : TangentSpace 𝓘(ℝ, EB) p →L[ℝ] TangentSpace 𝓘(ℝ, EB) r)
    (v : TangentSpace 𝓘(ℝ, EB) p) :
    @Eq EB ((h.symm ▸ L : TangentSpace 𝓘(ℝ, EB) p →L[ℝ] TangentSpace 𝓘(ℝ, EB) q) v) (L v) := by
  subst h; rfl

private theorem transport_clm_id_apply
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    {p q : B} (h : q = p) (v : TangentSpace 𝓘(ℝ, EB) p) :
    @Eq EB ((h ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) p) :
      TangentSpace 𝓘(ℝ, EB) p →L[ℝ] TangentSpace 𝓘(ℝ, EB) q) v) v := by
  subst h; rfl

private theorem mfderiv_apply_coe_eq_of_point_eq
    {E₁ E₂ B₁ B₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace B₁] [ChartedSpace E₁ B₁]
    [TopologicalSpace B₂] [ChartedSpace E₂ B₂]
    (f : B₁ → B₂) {p q : B₁} (h : p = q)
    (u : TangentSpace 𝓘(ℝ, E₁) p) (v : TangentSpace 𝓘(ℝ, E₁) q)
    (huv : @Eq E₁ u v) :
    @Eq E₂ (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f p u) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f q v) := by
  subst h
  have : u = v := huv
  rw [this]

theorem stationFlow_contMDiff (S : SmoothVacuumBlackHoleExterior) (s : ℝ) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (S.stationFlow s) :=
  S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem axialFlow_contMDiff (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (S.axialFlow θ₁ θ₂) :=
  S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)

theorem stationFlow_orbit_contMDiff (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun s => S.stationFlow s p) :=
  S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)

theorem axialFlow_orbit₁_contMDiff (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => S.axialFlow θ 0 p) :=
  S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)

theorem axialFlow_orbit₂_contMDiff (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => S.axialFlow 0 θ p) :=
  S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)

def stationFlowHomeo (S : SmoothVacuumBlackHoleExterior) (s : ℝ) : S.M ≃ₜ S.M where
  toFun := S.stationFlow s
  invFun := S.stationFlow (-s)
  left_inv := stationFlow_neg_cancel S s
  right_inv := stationFlow_cancel_neg S s
  continuous_toFun := (stationFlow_contMDiff S s).continuous
  continuous_invFun := (stationFlow_contMDiff S (-s)).continuous

def axialFlowHomeo (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) : S.M ≃ₜ S.M where
  toFun := S.axialFlow θ₁ θ₂
  invFun := S.axialFlow (-θ₁) (-θ₂)
  left_inv := axialFlow_neg_cancel S θ₁ θ₂
  right_inv := axialFlow_cancel_neg S θ₁ θ₂
  continuous_toFun := (axialFlow_contMDiff S θ₁ θ₂).continuous
  continuous_invFun := (axialFlow_contMDiff S (-θ₁) (-θ₂)).continuous

theorem stationFlow_curveVelocity (S : SmoothVacuumBlackHoleExterior) (p : S.M) (t : ℝ) :
    curveVelocity (I := 𝓘(ℝ, Coord5)) (fun s => S.stationFlow s p) t = S.T (S.stationFlow t p) := by
  unfold curveVelocity
  have heq : (fun s => S.stationFlow s p) =
      (fun u => S.stationFlow u (S.stationFlow t p)) ∘ (fun s => s - t) := by
    funext s
    simp only [Function.comp_apply, ← S.station_add, sub_add_cancel]
  rw [heq]
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
      (fun u => S.stationFlow u (S.stationFlow t p)) (t - t) :=
    (stationFlow_orbit_contMDiff S _).mdifferentiable (by simp) _
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t :=
    (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun s : ℝ => s - t)).contMDiff.mdifferentiable
      (by simp) _
  have hcomp_app := mfderiv_comp_apply (f := fun s : ℝ => s - t) t hd1 hd2 (1 : ℝ)
  rw [hcomp_app]
  have hsub : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ) = (1 : ℝ) := by
    have hfd : HasFDerivAt (fun s : ℝ => s - t) (ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_id t).sub_const t
    rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
  rw [hsub, sub_self, S.T_gen]

theorem stationFlow_mem_endRegion (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.endRegion) : S.stationFlow s p ∈ S.endRegion := by
  rcases hp with ⟨x, hx, rfl⟩
  refine ⟨timeShift5 s x, ?_, S.endChart_station s x hx⟩
  simpa [endDomain, spatialRadius_timeShift5] using hx

theorem axialFlow_mem_endRegion (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.endRegion) : S.axialFlow θ₁ θ₂ p ∈ S.endRegion := by
  rcases hp with ⟨x, hx, rfl⟩
  refine ⟨axialRot5 θ₁ θ₂ x, ?_, S.endChart_axial θ₁ θ₂ x hx⟩
  simpa [endDomain, spatialRadius_axialRot5] using hx

theorem endRegion_subset_exterior (S : SmoothVacuumBlackHoleExterior) :
    S.endRegion ⊆ S.exterior := by
  intro p hp
  have hcurve : S.timeOrient.IsFutureTimelikeCurveOn Set.univ (fun s => S.stationFlow s p) := by
    refine ⟨(stationFlow_orbit_contMDiff S p).contMDiffOn, fun t _ => ?_⟩
    rw [stationFlow_curveVelocity S p t]
    exact S.end_T_futureTimelike _ (stationFlow_mem_endRegion S t hp)
  constructor
  · refine ⟨S.stationFlow 1 p, stationFlow_mem_endRegion S 1 hp, ?_⟩
    refine TimeOrientation.TimelikePiece.chronological ⟨{
      start := 0
      finish := 1
      ordered := zero_lt_one
      curve := fun s => S.stationFlow s p
      start_eq := S.station_zero p
      finish_eq := rfl
      smooth := fun t _ => (stationFlow_orbit_contMDiff S p).contMDiffAt },
      hcurve.mono (Set.subset_univ _)⟩
  · refine ⟨S.stationFlow (-1) p, stationFlow_mem_endRegion S (-1) hp, ?_⟩
    refine TimeOrientation.TimelikePiece.chronological ⟨{
      start := -1
      finish := 0
      ordered := by norm_num
      curve := fun s => S.stationFlow s p
      start_eq := rfl
      finish_eq := S.station_zero p
      smooth := fun t _ => (stationFlow_orbit_contMDiff S p).contMDiffAt },
      hcurve.mono (Set.subset_univ _)⟩

/-! ## Section 2: Time-Orientation, Causality, and Domain Invariance -/

theorem lorentz_pair_ne_zero_of_timelike (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {u v : TangentSpace 𝓘(ℝ, Coord5) p}
    (hu : S.g.form p u u < 0) (hv : S.g.form p v v < 0) :
    S.g.form p u v ≠ 0 := by
  intro h0
  have hv0 : v ≠ 0 := by
    intro h; rw [h, map_zero] at hv; exact lt_irrefl 0 hv
  have hpos := ObserverFrame.positive_perpendicular S.g hu hv0 h0
  linarith

/-- Helper: smoothness of the metric pairing `g.form (f x) (u x) (v x)` along a map `f`
and two continuous tangent lifts along `f`. -/
theorem continuousAt_metric_pair {X : Type*} [TopologicalSpace X]
    (S : SmoothVacuumBlackHoleExterior) {f : X → S.M}
    {u v : (x : X) → TangentSpace 𝓘(ℝ, Coord5) (f x)} {x₀ : X}
    (hf : ContinuousAt f x₀)
    (hu : ContinuousAt (fun x => TotalSpace.mk' Coord5 (f x) (u x)) x₀)
    (hv : ContinuousAt (fun x => TotalSpace.mk' Coord5 (f x) (v x)) x₀) :
    ContinuousAt (fun x => S.g.form (f x) (u x) (v x)) x₀ := by
  let q₀ := f x₀
  let tr := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) q₀
  have hbase : ∀ᶠ x in 𝓝 x₀, f x ∈ tr.baseSet :=
    hf.eventually (tr.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) q₀))
  have hg : ContinuousAt
      (fun x => ContinuousLinearMap.inCoordinates Coord5 (TangentSpace 𝓘(ℝ, Coord5))
        (Coord5 →L[ℝ] ℝ) (fun r : S.M => TangentSpace 𝓘(ℝ, Coord5) r →L[ℝ] ℝ)
        q₀ (f x) q₀ (f x) (S.g.form (f x))) x₀ :=
    (((contMDiffAt_hom_bundle _).mp (S.g.smooth_form q₀)).2.continuousAt).comp hf
  have htr_cont : ContinuousAt (fun z : TangentBundle 𝓘(ℝ, Coord5) S.M => (tr z).2)
      ((fun x => TotalSpace.mk' Coord5 (f x) (u x)) x₀) :=
    continuous_snd.continuousAt.comp (tr.continuousOn.continuousAt
      (tr.open_source.mem_nhds (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) q₀)))
  have htr_cont' : ContinuousAt (fun z : TangentBundle 𝓘(ℝ, Coord5) S.M => (tr z).2)
      ((fun x => TotalSpace.mk' Coord5 (f x) (v x)) x₀) :=
    continuous_snd.continuousAt.comp (tr.continuousOn.continuousAt
      (tr.open_source.mem_nhds (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) q₀)))
  have hu' : ContinuousAt (fun x => (tr (TotalSpace.mk' Coord5 (f x) (u x))).2) x₀ :=
    ContinuousAt.comp (g := fun z : TangentBundle 𝓘(ℝ, Coord5) S.M => (tr z).2)
      (f := fun x => TotalSpace.mk' Coord5 (f x) (u x)) htr_cont hu
  have hv' : ContinuousAt (fun x => (tr (TotalSpace.mk' Coord5 (f x) (v x))).2) x₀ :=
    ContinuousAt.comp (g := fun z : TangentBundle 𝓘(ℝ, Coord5) S.M => (tr z).2)
      (f := fun x => TotalSpace.mk' Coord5 (f x) (v x)) htr_cont' hv
  refine ((hg.clm_apply hu').clm_apply hv').congr ?_
  filter_upwards [hbase] with x hx
  rw [inCoordinates_apply_eq₂ hx hx (show f x ∈ (trivializationAt ℝ (fun _ : S.M => ℝ) q₀).baseSet from trivial)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  have hs1 : tr.symm (f x) (tr (TotalSpace.mk' Coord5 (f x) (u x))).2 = u x :=
    tr.symm_apply_apply_mk hx _
  have hs2 : tr.symm (f x) (tr (TotalSpace.mk' Coord5 (f x) (v x))).2 = v x :=
    tr.symm_apply_apply_mk hx _
  rw [hs1, hs2]

/-- Product tangent bundle trivialization at `(x₀, p)` evaluated at `(x, p)` is the identity
when the first factor has identity charts. -/
private theorem trivializationAt_prod_same_second
    {EX HX EM M : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] [ChartedSpace HX EX]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace M] [ChartedSpace EM M]
    {IX : ModelWithCorners ℝ EX HX}
    [IsManifold IX ∞ EX] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (hIX_range : Set.range IX = Set.univ)
    (hchartX : ∀ a b : EX, ((chartAt HX a).extend IX) b = b ∧
      ((chartAt HX a).extend IX).symm b = b)
    (x₀ x : EX) (p : M) (u : EX) (v : TangentSpace 𝓘(ℝ, EM) p) :
    (trivializationAt (EX × EM) (TangentSpace (IX.prod 𝓘(ℝ, EM))) (x₀, p)
      (TotalSpace.mk' (EX × EM) (x, p) ((u, v) : TangentSpace (IX.prod 𝓘(ℝ, EM)) (x, p)))).2 =
      (u, (v : EM)) := by
  rw [TangentBundle.trivializationAt_apply]
  have hrange : Set.range (IX.prod 𝓘(ℝ, EM)) = Set.univ := by
    ext ⟨a, b⟩; simp [ModelWithCorners.prod, hIX_range]
  rw [hrange, fderivWithin_univ]
  let c := chartAt EM p
  have hpc : p ∈ c.source := mem_chart_source EM p
  have hpt : ((chartAt (ModelProd HX EM) (x, p)).extend (IX.prod 𝓘(ℝ, EM))) (x, p) = (x, c p) := by
    change (((chartAt HX x).extend IX) x, c p) = (x, c p)
    rw [(hchartX x x).1]
  have hev : ((chartAt (ModelProd HX EM) (x₀, p)).extend (IX.prod 𝓘(ℝ, EM)) ∘
      ((chartAt (ModelProd HX EM) (x, p)).extend (IX.prod 𝓘(ℝ, EM))).symm) =ᶠ[𝓝 (x, c p)] id := by
    have hmem : ∀ᶠ z : EX × EM in 𝓝 (x, c p), z.2 ∈ c.target :=
      continuousAt_snd.eventually (c.open_target.mem_nhds (c.map_source hpc))
    filter_upwards [hmem] with ⟨a, b⟩ hb
    change (((chartAt HX x₀).extend IX) (((chartAt HX x).extend IX).symm a),
      c (c.symm b)) = (a, b)
    rw [(hchartX x a).2, (hchartX x₀ a).1, c.right_inv hb]
  rw [hpt, hev.fderiv_eq, fderiv_id]
  rfl

/-- Product tangent bundle trivialization on `ℝ × M` acts as the identity on pure `ℝ`-vectors `(a, 0)`. -/
private theorem trivializationAt_real_prod_fst
    {EM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (t₀ t : ℝ) {p₀ p : M} (hp : p ∈ (chartAt EM p₀).source) (a : ℝ) :
    (trivializationAt (ℝ × EM) (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM))) (t₀, p₀)
      (TotalSpace.mk' (ℝ × EM) (t, p) ((a, (0 : TangentSpace 𝓘(ℝ, EM) p)) :
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) (t, p)))).2 = (a, (0 : EM)) := by
  rw [TangentBundle.trivializationAt_apply]
  have hrange : Set.range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) = Set.univ := by
    ext ⟨x, y⟩; simp [ModelWithCorners.prod]
  rw [hrange, fderivWithin_univ]
  let c₀ := chartAt EM p₀
  let c := chartAt EM p
  have hpc : p ∈ c.source := mem_chart_source EM p
  have htr_sm : ContDiffAt ℝ ∞ (c₀ ∘ c.symm) (c p) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p₀)
        (by rw [c.left_inv hpc]; exact hp)).comp (c p)
        (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p)
          (c.map_source hpc)))
  have hfd_g : DifferentiableAt ℝ (c₀ ∘ c.symm) (c p) := htr_sm.differentiableAt (by simp)
  have hfd : HasFDerivAt (fun z : ℝ × EM => (z.1, (c₀ ∘ c.symm) z.2))
      ((ContinuousLinearMap.fst ℝ ℝ EM).prod
        ((fderiv ℝ (c₀ ∘ c.symm) (c p)).comp (ContinuousLinearMap.snd ℝ ℝ EM))) (t, c p) :=
    (ContinuousLinearMap.fst ℝ ℝ EM).hasFDerivAt.prodMk
      (hfd_g.hasFDerivAt.comp (t, c p) (ContinuousLinearMap.snd ℝ ℝ EM).hasFDerivAt)
  have hfun : ((chartAt (ModelProd ℝ EM) (t₀, p₀)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) ∘
      ((chartAt (ModelProd ℝ EM) (t, p)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM))).symm) =
      fun z : ℝ × EM => (z.1, (c₀ ∘ c.symm) z.2) := rfl
  have hpt : ((chartAt (ModelProd ℝ EM) (t, p)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM))) (t, p) = (t, c p) := rfl
  rw [hfun, hpt, hfd.fderiv]
  simp

/-- Pushing a fixed tangent vector along a smooth 1-parameter family of maps is continuous in the
tangent bundle. -/
theorem continuousAt_tangentPush_param (S : SmoothVacuumBlackHoleExterior)
    (Ψ : ℝ → S.M → S.M)
    (hSmooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ x.1 x.2))
    (p : S.M) (v : TangentSpace 𝓘(ℝ, Coord5) p) (t₀ : ℝ) :
    ContinuousAt (fun t : ℝ => TotalSpace.mk' Coord5 (Ψ t p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) p v)) t₀ := by
  let f : ℝ → ℝ × S.M := fun t => (t, p)
  let F : ℝ × S.M → S.M := fun x => Ψ x.1 x.2
  have hf_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∞ f :=
    contMDiff_id.prodMk contMDiff_const
  let trProd := trivializationAt (ℝ × Coord5)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) (t₀, p)
  let trM := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (Ψ t₀ p)
  have htr_mem_p : ∀ t : ℝ, (t, p) ∈ trProd.baseSet := by
    intro t
    change (t, p) ∈ (chartAt ℝ t₀).source ×ˢ (chartAt Coord5 p).source
    exact ⟨mem_univ t, mem_chart_source Coord5 p⟩
  have hcoord : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × Coord5) →L[ℝ] Coord5) ∞
      (fun t => inTangentCoordinates (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        f (F ∘ f) (fun t => mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F (f t)) t₀ t) t₀ := by
    have h1 := (hSmooth.contMDiffAt (x := (t₀, p))).mfderiv_const (m := ∞) (by simp)
    exact h1.comp t₀ hf_sm.contMDiffAt
  let v_prod : (t : ℝ) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (t, p) := fun _ => ((0 : ℝ), v)
  let v0 : ℝ × Coord5 := ((0 : ℝ), (v : Coord5))
  have htr_eq : ∀ t : ℝ,
      (trivializationAt (ℝ × Coord5) (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) (t₀, p)
        (TotalSpace.mk' (ℝ × Coord5) (t, p) (v_prod t))).2 = v0 := fun t =>
    trivializationAt_prod_same_second (IX := 𝓘(ℝ, ℝ)) (by simp) (fun _ _ => ⟨rfl, rfl⟩) t₀ t p 0 v
  have htan_eq : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F (t, p) (v_prod t) := by
    intro t
    have hcomp : Ψ t = F ∘ (fun q : S.M => (t, q)) := rfl
    have hpair := mfderiv_prodMk (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (x := p) (f := fun _ : S.M => t) (g := fun q : S.M => q)
      ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
    have h0v : mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun q : S.M => (t, q)) p v = v_prod t := by
      rw [hpair]
      change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun _ : S.M => t) p v,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun q : S.M => q) p v) = v_prod t
      rw [mfderiv_const]
      change ((0 : ℝ), mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id p v) = v_prod t
      rw [mfderiv_id]
      rfl
    have hcm := mfderiv_comp_apply p (hSmooth.mdifferentiable (by simp) _)
      ((contMDiff_const.prodMk contMDiff_id :
        ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∞ (fun q : S.M => (t, q))).mdifferentiable (by simp) _) v
    rw [hcomp, hcm, h0v]
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(hSmooth.continuous.comp hf_sm.continuous).continuousAt, ?_⟩
  have hbase_M : ∀ᶠ t in 𝓝 t₀, Ψ t p ∈ trM.baseSet :=
    (hSmooth.continuous.comp hf_sm.continuous).continuousAt.eventually
      (trM.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (Ψ t₀ p)))
  refine (hcoord.continuousAt.clm_apply (continuousAt_const (y := v0))).congr ?_
  filter_upwards [hbase_M] with t ht
  rw [htan_eq t]
  change (ContinuousLinearMap.inCoordinates (ℝ × Coord5)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) Coord5 (TangentSpace 𝓘(ℝ, Coord5))
    (t₀, p) (t, p) (Ψ t₀ p) (Ψ t p)
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F (t, p))) v0 = _
  rw [ContinuousLinearMap.inCoordinates_eq (htr_mem_p t) ht]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hs : ((trivializationAt (ℝ × Coord5)
      (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) (t₀, p)).continuousLinearEquivAt ℝ (t, p)
      (htr_mem_p t)).symm v0 = v_prod t := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (htr_eq t).symm
  rw [hs]
  rfl

theorem isometry_family_preserves_timeOrient (S : SmoothVacuumBlackHoleExterior)
    (Ψ : ℝ → S.M → S.M)
    (hSmooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ x.1 x.2))
    (hZero : ∀ p, Ψ 0 p = p)
    (hIsom : ∀ s p u v, S.g.form (Ψ s p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ s) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ s) p v) = S.g.form p u v)
    (s : ℝ) (p : S.M) :
    S.g.form (Ψ s p) (S.timeOrient.field (Ψ s p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ s) p (S.timeOrient.field p)) < 0 := by
  let φ : ℝ → ℝ := fun t =>
    S.g.form (Ψ t p) (S.timeOrient.field (Ψ t p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) p (S.timeOrient.field p))
  have hψ_cont : Continuous (fun t : ℝ => Ψ t p) :=
    hSmooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    exact continuousAt_metric_pair S hψ_cont.continuousAt
      (S.timeOrient.continuous.comp hψ_cont).continuousAt
      (continuousAt_tangentPush_param S Ψ hSmooth p (S.timeOrient.field p) t₀)
  have hφ0 : φ 0 < 0 := by
    have h0 : Ψ 0 = id := funext hZero
    dsimp only [φ]
    rw [h0, mfderiv_id]
    exact S.timeOrient.timelike p
  have hφ_ne : ∀ t : ℝ, φ t ≠ 0 := by
    intro t
    refine lorentz_pair_ne_zero_of_timelike S (Ψ t p) (S.timeOrient.timelike (Ψ t p)) ?_
    rw [hIsom t p]
    exact S.timeOrient.timelike p
  by_contra hge
  push Not at hge
  have hpos : 0 < φ s := lt_of_le_of_ne hge (Ne.symm (hφ_ne s))
  obtain ⟨t, _, ht0⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ s)
    hφ_cont.continuousOn ⟨hφ0.le, hpos.le⟩
  exact hφ_ne t ht0

/-- Any smooth isometry `f : S.M → S.M` preserving the future cone preserves `Chronological`
and `Causal`. -/
theorem isometry_preserves_futureCausal (S : SmoothVacuumBlackHoleExterior)
    (f : S.M → S.M)
    (hIsom : ∀ p u v, S.g.form (f p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) = S.g.form p u v)
    (hFut : ∀ p, S.g.form (f p) (S.timeOrient.field (f p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (S.timeOrient.field p)) < 0)
    (p : S.M) (v : TangentSpace 𝓘(ℝ, Coord5) p) :
    (S.g.form p v v < 0 ∧ S.g.form p (S.timeOrient.field p) v < 0 →
      S.g.form (f p) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) < 0 ∧
      S.g.form (f p) (S.timeOrient.field (f p))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) < 0) ∧
    (S.g.FutureCausalAt (S.timeOrient.field p) v ∧ v ≠ 0 →
      S.g.FutureCausalAt (S.timeOrient.field (f p))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) ∧
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v ≠ 0) := by
  let L := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p
  have hLt_tl : S.g.form (f p) (L (S.timeOrient.field p)) (L (S.timeOrient.field p)) < 0 := by
    rw [hIsom]; exact S.timeOrient.timelike p
  have hLinj : Function.Injective L := by
    intro a b hab
    apply S.g.eq_of_form_eq
    intro z
    rw [← hIsom p a z, ← hIsom p b z, hab]
  constructor
  · rintro ⟨hv_tl, hv_fut⟩
    refine ⟨by rw [hIsom]; exact hv_tl, ?_⟩
    have hv_ne : v ≠ 0 := fun h => by rw [h, map_zero] at hv_tl; exact lt_irrefl 0 hv_tl
    have hLv_ne : L v ≠ 0 := fun h => hv_ne (hLinj (h.trans (map_zero L).symm))
    have hLv_fc : S.g.FutureCausalAt (L (S.timeOrient.field p)) (L v) :=
      ⟨by rw [hIsom]; exact hv_tl.le, by rw [hIsom]; exact hv_fut.le⟩
    have hT_lt : S.g.form (f p) (L (S.timeOrient.field p)) (S.timeOrient.field (f p)) < 0 := by
      rw [S.g.symmetric]; exact hFut p
    have hneg := S.g.pair_neg_of_future hLt_tl (S.timeOrient.timelike (f p)) hT_lt hLv_fc hLv_ne
    exact hneg
  · rintro ⟨hv_fc, hv_ne⟩
    have hLv_ne : L v ≠ 0 := fun h => hv_ne (hLinj (h.trans (map_zero L).symm))
    have hLv_fc : S.g.FutureCausalAt (L (S.timeOrient.field p)) (L v) :=
      ⟨by rw [hIsom]; exact hv_fc.1, by rw [hIsom]; exact hv_fc.2⟩
    have hT_lt : S.g.form (f p) (L (S.timeOrient.field p)) (S.timeOrient.field (f p)) < 0 := by
      rw [S.g.symmetric]; exact hFut p
    have hneg := S.g.pair_neg_of_future hLt_tl (S.timeOrient.timelike (f p)) hT_lt hLv_fc hLv_ne
    exact ⟨⟨by rw [hIsom]; exact hv_fc.1, hneg.le⟩, hLv_ne⟩

theorem isometry_preserves_chronological (S : SmoothVacuumBlackHoleExterior)
    (f : S.M → S.M) (hf : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ f)
    (hIsom : ∀ p u v, S.g.form (f p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) = S.g.form p u v)
    (hFut : ∀ p, S.g.form (f p) (S.timeOrient.field (f p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (S.timeOrient.field p)) < 0)
    {p q : S.M} (h : S.timeOrient.Chronological p q) :
    S.timeOrient.Chronological (f p) (f q) := by
  induction h with
  | single hpiece =>
    rcases hpiece with ⟨c, hc⟩
    refine TimeOrientation.TimelikePiece.chronological ⟨{
      start := c.start
      finish := c.finish
      ordered := c.ordered
      curve := f ∘ c.curve
      start_eq := by simp [c.start_eq]
      finish_eq := by simp [c.finish_eq]
      smooth := fun t ht => hf.contMDiffAt.comp t (c.smooth t ht) }, ?_⟩
    refine ⟨hf.comp_contMDiffOn hc.1, fun t ht => ?_⟩
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (f ∘ c.curve) t =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t) := by
      unfold curveVelocity
      exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) _)
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    dsimp only
    rw [hvel]
    exact (isometry_preserves_futureCausal S f hIsom hFut (c.curve t) _).1 (hc.2 t ht)
  | tail _ hpiece ih =>
    rcases hpiece with ⟨c, hc⟩
    refine ih.trans (TimeOrientation.TimelikePiece.chronological ⟨{
      start := c.start
      finish := c.finish
      ordered := c.ordered
      curve := f ∘ c.curve
      start_eq := by simp [c.start_eq]
      finish_eq := by simp [c.finish_eq]
      smooth := fun t ht => hf.contMDiffAt.comp t (c.smooth t ht) }, ?_⟩)
    refine ⟨hf.comp_contMDiffOn hc.1, fun t ht => ?_⟩
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (f ∘ c.curve) t =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t) := by
      unfold curveVelocity
      exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) _)
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    dsimp only
    rw [hvel]
    exact (isometry_preserves_futureCausal S f hIsom hFut (c.curve t) _).1 (hc.2 t ht)

theorem stationFlow_preserves_timeOrient (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    S.g.form (S.stationFlow s p) (S.timeOrient.field (S.stationFlow s p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.timeOrient.field p)) < 0 :=
  isometry_family_preserves_timeOrient S S.stationFlow S.station_smooth S.station_zero S.station_isom s p

theorem axialFlow_preserves_timeOrient (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) (p : S.M) :
    S.g.form (S.axialFlow θ₁ θ₂ p) (S.timeOrient.field (S.axialFlow θ₁ θ₂ p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.timeOrient.field p)) < 0 := by
  let Ψ : ℝ → S.M → S.M := fun t q => S.axialFlow (t * θ₁) (t * θ₂) q
  have hSm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ x.1 x.2) := by
    have hm1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × S.M => x.1 * θ₁) :=
      (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
    have hm2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × S.M => x.1 * θ₂) :=
      (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
    exact S.axial_smooth.comp ((hm1.prodMk hm2).prodMk contMDiff_snd)
  have h0 : ∀ q, Ψ 0 q = q := fun q => by simp [Ψ, S.axial_zero]
  have hI : ∀ t q u v, S.g.form (Ψ t q)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) q u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) q v) = S.g.form q u v :=
    fun t q u v => S.axial_isom (t * θ₁) (t * θ₂) q u v
  have h1 := isometry_family_preserves_timeOrient S Ψ hSm h0 hI 1 p
  have hΨ1 : Ψ 1 = S.axialFlow θ₁ θ₂ := funext fun q => by simp [Ψ]
  rw [hΨ1] at h1
  exact h1

theorem stationFlow_preserves_chronological (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    {p q : S.M} (h : S.timeOrient.Chronological p q) :
    S.timeOrient.Chronological (S.stationFlow s p) (S.stationFlow s q) :=
  isometry_preserves_chronological S (S.stationFlow s) (stationFlow_contMDiff S s)
    (S.station_isom s) (stationFlow_preserves_timeOrient S s) h

theorem axialFlow_preserves_chronological (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ)
    {p q : S.M} (h : S.timeOrient.Chronological p q) :
    S.timeOrient.Chronological (S.axialFlow θ₁ θ₂ p) (S.axialFlow θ₁ θ₂ q) :=
  isometry_preserves_chronological S (S.axialFlow θ₁ θ₂) (axialFlow_contMDiff S θ₁ θ₂)
    (S.axial_isom θ₁ θ₂) (axialFlow_preserves_timeOrient S θ₁ θ₂) h

theorem stationFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : S.stationFlow s p ∈ S.exterior := by
  rcases hp with ⟨⟨b, hb, hpb⟩, ⟨a, ha, hap⟩⟩
  exact ⟨⟨S.stationFlow s b, stationFlow_mem_endRegion S s hb,
      stationFlow_preserves_chronological S s hpb⟩,
    ⟨S.stationFlow s a, stationFlow_mem_endRegion S s ha,
      stationFlow_preserves_chronological S s hap⟩⟩

theorem axialFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : S.axialFlow θ₁ θ₂ p ∈ S.exterior := by
  rcases hp with ⟨⟨b, hb, hpb⟩, ⟨a, ha, hap⟩⟩
  exact ⟨⟨S.axialFlow θ₁ θ₂ b, axialFlow_mem_endRegion S θ₁ θ₂ hb,
      axialFlow_preserves_chronological S θ₁ θ₂ hpb⟩,
    ⟨S.axialFlow θ₁ θ₂ a, axialFlow_mem_endRegion S θ₁ θ₂ ha,
      axialFlow_preserves_chronological S θ₁ θ₂ hap⟩⟩

theorem axialFlow_preimage_exterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) :
    S.axialFlow θ₁ θ₂ ⁻¹' S.exterior = S.exterior := by
  ext p
  constructor
  · intro hp
    have := axialFlow_mem_exterior S (-θ₁) (-θ₂) hp
    rwa [axialFlow_neg_cancel] at this
  · exact axialFlow_mem_exterior S θ₁ θ₂

theorem axialFlow_mem_frontier_exterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ frontier S.exterior) : S.axialFlow θ₁ θ₂ p ∈ frontier S.exterior := by
  have hpre : (axialFlowHomeo S (-θ₁) (-θ₂)) ⁻¹' S.exterior = S.exterior :=
    axialFlow_preimage_exterior S (-θ₁) (-θ₂)
  have hfr : (axialFlowHomeo S (-θ₁) (-θ₂)) ⁻¹' frontier S.exterior = frontier S.exterior := by
    rw [Homeomorph.preimage_frontier, hpre]
  have hp' : S.axialFlow θ₁ θ₂ p ∈ (axialFlowHomeo S (-θ₁) (-θ₂)) ⁻¹' frontier S.exterior := by
    change S.axialFlow (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) ∈ frontier S.exterior
    rwa [axialFlow_neg_cancel]
  rwa [hfr] at hp'

theorem axialFlow_mem_horizonEmb_range (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ)
    (q : S.H) : S.axialFlow θ₁ θ₂ (S.horizonEmb q) ∈ Set.range S.horizonEmb := by
  rw [S.horizonEmb_range]
  have hmem : S.horizonEmb q ∈ S.slice ∩ frontier S.exterior :=
    S.horizonEmb_range ▸ Set.mem_range_self q
  exact ⟨S.slice_axial θ₁ θ₂ _ hmem.1, axialFlow_mem_frontier_exterior S θ₁ θ₂ hmem.2⟩

/-! ## Section 3: Smoothness, Pushforwards, and Commutation of Killing Fields -/

theorem mfderiv_stationFlow_T (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.T p) = S.T (S.stationFlow s p) := by
  rw [S.T_gen, S.T_gen]
  have hd1 := (stationFlow_contMDiff S s).mdifferentiable (by simp) p
  have hd2 := (stationFlow_orbit_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
  have hcomp := mfderiv_comp_apply (0 : ℝ) (f := fun t => S.stationFlow t p) (g := S.stationFlow s)
    (by simpa [S.station_zero] using hd1) hd2 (1 : ℝ)
  have hfun : S.stationFlow s ∘ (fun t => S.stationFlow t p) =
      fun t => S.stationFlow t (S.stationFlow s p) := by
    funext t
    simp only [Function.comp_apply, ← S.station_add, add_comm]
  rw [hfun] at hcomp
  have haux : ∀ {r : S.M}, r = p → ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) r w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p w := by
    rintro _ rfl _; rfl
  rw [← haux (S.station_zero p)]
  exact hcomp.symm

theorem mfderiv_axialFlow_T (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.T p) =
      S.T (S.axialFlow θ₁ θ₂ p) := by
  rw [S.T_gen, S.T_gen]
  have hd1 := (axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) p
  have hd2 := (stationFlow_orbit_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
  have hcomp := mfderiv_comp_apply (0 : ℝ) (f := fun t => S.stationFlow t p) (g := S.axialFlow θ₁ θ₂)
    (by simpa [S.station_zero] using hd1) hd2 (1 : ℝ)
  have hfun : S.axialFlow θ₁ θ₂ ∘ (fun t => S.stationFlow t p) =
      fun t => S.stationFlow t (S.axialFlow θ₁ θ₂ p) := by
    funext t
    simp only [Function.comp_apply, S.flow_comm]
  rw [hfun] at hcomp
  have haux : ∀ {r : S.M}, r = p → ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) r w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p w := by
    rintro _ rfl _; rfl
  rw [← haux (S.station_zero p)]
  exact hcomp.symm

theorem mfderiv_stationFlow_Φ₁ (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.Φ₁ p) =
      S.Φ₁ (S.stationFlow s p) := by
  rw [S.Φ₁_gen, S.Φ₁_gen]
  have hd1 := (stationFlow_contMDiff S s).mdifferentiable (by simp) p
  have hd2 := (axialFlow_orbit₁_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
  have hcomp := mfderiv_comp_apply (0 : ℝ) (f := fun θ => S.axialFlow θ 0 p) (g := S.stationFlow s)
    (by simpa [S.axial_zero] using hd1) hd2 (1 : ℝ)
  have hfun : S.stationFlow s ∘ (fun θ => S.axialFlow θ 0 p) =
      fun θ => S.axialFlow θ 0 (S.stationFlow s p) := by
    funext θ
    simp only [Function.comp_apply, S.flow_comm]
  rw [hfun] at hcomp
  have haux : ∀ {r : S.M}, r = p → ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) r w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p w := by
    rintro _ rfl _; rfl
  rw [← haux (S.axial_zero p)]
  exact hcomp.symm

theorem mfderiv_stationFlow_Φ₂ (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.Φ₂ p) =
      S.Φ₂ (S.stationFlow s p) := by
  rw [S.Φ₂_gen, S.Φ₂_gen]
  have hd1 := (stationFlow_contMDiff S s).mdifferentiable (by simp) p
  have hd2 := (axialFlow_orbit₂_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
  have hcomp := mfderiv_comp_apply (0 : ℝ) (f := fun θ => S.axialFlow 0 θ p) (g := S.stationFlow s)
    (by simpa [S.axial_zero] using hd1) hd2 (1 : ℝ)
  have hfun : S.stationFlow s ∘ (fun θ => S.axialFlow 0 θ p) =
      fun θ => S.axialFlow 0 θ (S.stationFlow s p) := by
    funext θ
    simp only [Function.comp_apply, S.flow_comm]
  rw [hfun] at hcomp
  have haux : ∀ {r : S.M}, r = p → ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) r w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p w := by
    rintro _ rfl _; rfl
  rw [← haux (S.axial_zero p)]
  exact hcomp.symm

theorem mfderiv_axialFlow_Φ₁ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.Φ₁ p) =
      S.Φ₁ (S.axialFlow θ₁ θ₂ p) := by
  rw [S.Φ₁_gen, S.Φ₁_gen]
  have hd1 := (axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) p
  have hd2 := (axialFlow_orbit₁_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
  have hcomp := mfderiv_comp_apply (0 : ℝ) (f := fun θ => S.axialFlow θ 0 p) (g := S.axialFlow θ₁ θ₂)
    (by simpa [S.axial_zero] using hd1) hd2 (1 : ℝ)
  have hfun : S.axialFlow θ₁ θ₂ ∘ (fun θ => S.axialFlow θ 0 p) =
      fun θ => S.axialFlow θ 0 (S.axialFlow θ₁ θ₂ p) := by
    funext θ
    simp only [Function.comp_apply, ← S.axial_add, add_comm, add_zero]
  rw [hfun] at hcomp
  have haux : ∀ {r : S.M}, r = p → ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) r w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p w := by
    rintro _ rfl _; rfl
  rw [← haux (S.axial_zero p)]
  exact hcomp.symm

theorem mfderiv_axialFlow_Φ₂ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.Φ₂ p) =
      S.Φ₂ (S.axialFlow θ₁ θ₂ p) := by
  rw [S.Φ₂_gen, S.Φ₂_gen]
  have hd1 := (axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) p
  have hd2 := (axialFlow_orbit₂_contMDiff S p).mdifferentiable (by simp) (0 : ℝ)
  have hcomp := mfderiv_comp_apply (0 : ℝ) (f := fun θ => S.axialFlow 0 θ p) (g := S.axialFlow θ₁ θ₂)
    (by simpa [S.axial_zero] using hd1) hd2 (1 : ℝ)
  have hfun : S.axialFlow θ₁ θ₂ ∘ (fun θ => S.axialFlow 0 θ p) =
      fun θ => S.axialFlow 0 θ (S.axialFlow θ₁ θ₂ p) := by
    funext θ
    simp only [Function.comp_apply, ← S.axial_add, add_comm, add_zero]
  rw [hfun] at hcomp
  have haux : ∀ {r : S.M}, r = p → ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) r w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p w := by
    rintro _ rfl _; rfl
  rw [← haux (S.axial_zero p)]
  exact hcomp.symm

theorem stationFlow_mem_regularExterior (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : S.stationFlow s p ∈ regularExterior S := by
  refine ⟨stationFlow_mem_exterior S s hp.1, fun c hc => hp.2 c ?_⟩
  apply (S.g.toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
    S.g.toPseudoRiemannianMetric (S.stationFlow s) rfl
    (fun q u v => (S.station_isom s q u v).symm) p).injective
  rw [map_add, map_smul, map_smul, map_zero, mfderiv_stationFlow_Φ₁, mfderiv_stationFlow_Φ₂]
  exact hc

theorem axialFlow_mem_regularExterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : S.axialFlow θ₁ θ₂ p ∈ regularExterior S := by
  refine ⟨axialFlow_mem_exterior S θ₁ θ₂ hp.1, fun c hc => hp.2 c ?_⟩
  apply (S.g.toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
    S.g.toPseudoRiemannianMetric (S.axialFlow θ₁ θ₂) rfl
    (fun q u v => (S.axial_isom θ₁ θ₂ q u v).symm) p).injective
  rw [map_add, map_smul, map_smul, map_zero, mfderiv_axialFlow_Φ₁, mfderiv_axialFlow_Φ₂]
  exact hc

/-- Smoothness (`C^∞`) of the infinitesimal generator of any smooth 1-parameter flow. -/
theorem flowGenerator_smooth (S : SmoothVacuumBlackHoleExterior)
    (Ψ : ℝ → S.M → S.M)
    (hSmooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ x.1 x.2))
    (hZero : ∀ p, Ψ 0 p = p)
    (X : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M)
    (hGen : ∀ p, X p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Ψ s p) 0 (1 : ℝ)) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞ (T% X) := by
  intro p₀
  rw [Bundle.contMDiffAt_section]
  let f : S.M → ℝ × S.M := fun p => ((0 : ℝ), p)
  let F : ℝ × S.M → S.M := fun x => Ψ x.1 x.2
  have hf_sm : ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∞ f :=
    contMDiff_const.prodMk contMDiff_id
  let trProd := trivializationAt (ℝ × Coord5)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) ((0 : ℝ), p₀)
  let trM := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀
  have hcoord : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, (ℝ × Coord5) →L[ℝ] Coord5) ∞
      (fun p => inTangentCoordinates (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        f (F ∘ f) (fun p => mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F (f p)) p₀ p) p₀ := by
    have h1 := (hSmooth.contMDiffAt (x := ((0 : ℝ), p₀))).mfderiv_const (m := ∞) (by simp)
    exact h1.comp p₀ hf_sm.contMDiffAt
  have hconst_vec : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × Coord5) ∞
      (fun _ : S.M => ((1 : ℝ), (0 : Coord5))) p₀ := contMDiffAt_const
  have happ := hcoord.clm_apply hconst_vec
  refine happ.congr_of_eventuallyEq ?_
  filter_upwards [trM.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀)] with p hp
  have hp_prod : ((0 : ℝ), p) ∈ trProd.baseSet := by
    change ((0 : ℝ), p) ∈ (chartAt ℝ (0 : ℝ)).source ×ˢ (chartAt Coord5 p₀).source
    exact ⟨mem_univ (0 : ℝ), hp⟩
  let v10 : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ((0 : ℝ), p) :=
    ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) p))
  have hXeq : X p = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p) v10 := by
    rw [hGen p]
    have hcomp : (fun s => Ψ s p) = F ∘ (fun s : ℝ => (s, p)) := rfl
    have hpair := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (x := (0 : ℝ)) (f := fun s : ℝ => s) (g := fun _ : ℝ => p)
      ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
    let oneT : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have h10 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun s : ℝ => (s, p)) (0 : ℝ) oneT = v10 := by
      rw [hpair]
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) (0 : ℝ) oneT,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p) (0 : ℝ) oneT) = v10
      rw [mfderiv_const]
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ) oneT, (0 : TangentSpace 𝓘(ℝ, Coord5) p)) = v10
      rw [mfderiv_id]; rfl
    have hcm := mfderiv_comp_apply (g := F) (f := fun s : ℝ => (s, p)) (0 : ℝ)
      (hSmooth.mdifferentiable (by simp) _)
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∞ (fun s : ℝ => (s, p))).mdifferentiable (by simp) _)
      oneT
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (F ∘ (fun s : ℝ => (s, p))) (0 : ℝ) oneT = _
    rw [hcm, h10]
  have hFp : F (f p) = p := hZero p
  have hFp0 : F (f p₀) = p₀ := hZero p₀
  have hbase_F : F (f p) ∈ (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (F (f p₀))).baseSet := by
    rw [hFp, hFp0]; exact hp
  change (trM (TotalSpace.mk' Coord5 p (X p))).2 =
    (ContinuousLinearMap.inCoordinates (ℝ × Coord5)
      (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) Coord5 (TangentSpace 𝓘(ℝ, Coord5))
      ((0 : ℝ), p₀) ((0 : ℝ), p) (F (f p₀)) (F (f p))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) F ((0 : ℝ), p))) ((1 : ℝ), (0 : Coord5))
  rw [ContinuousLinearMap.inCoordinates_eq hp_prod hbase_F]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsymm : ((trivializationAt (ℝ × Coord5)
      (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) ((0 : ℝ), p₀)).continuousLinearEquivAt ℝ
      ((0 : ℝ), p) hp_prod).symm ((1 : ℝ), (0 : Coord5)) = v10 := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (trivializationAt_real_prod_fst (0 : ℝ) (0 : ℝ) hp (1 : ℝ)).symm
  rw [hsymm, ← hXeq]
  have haux : ∀ {q q₀ : S.M} (hq : q = p) (hq0 : q₀ = p₀)
      (hqmem : q ∈ (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) q₀).baseSet)
      (w : Coord5),
      (trM (TotalSpace.mk' Coord5 p w)).2 =
        ((trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) q₀).continuousLinearEquivAt ℝ q hqmem) w := by
    rintro _ _ rfl rfl _ _; rfl
  exact haux hFp hFp0 hbase_F (X p)

theorem T_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞ (T% S.T) :=
  flowGenerator_smooth S S.stationFlow S.station_smooth S.station_zero S.T S.T_gen

theorem Φ₁_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞ (T% S.Φ₁) :=
  flowGenerator_smooth S (fun θ p => S.axialFlow θ 0 p)
    (S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
    S.axial_zero S.Φ₁ S.Φ₁_gen

theorem Φ₂_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞ (T% S.Φ₂) :=
  flowGenerator_smooth S (fun θ p => S.axialFlow 0 θ p)
    (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
    S.axial_zero S.Φ₂ S.Φ₂_gen

theorem isOpen_regularExterior (S : SmoothVacuumBlackHoleExterior) :
    IsOpen (regularExterior S) := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  have hExt : ∀ᶠ p in 𝓝 p₀, p ∈ S.exterior := (isOpen_exterior S).mem_nhds hp₀.1
  let tr := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀
  have hbase : ∀ᶠ p in 𝓝 p₀, p ∈ tr.baseSet :=
    tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀)
  -- At `p₀`, `Φ₁ p₀` and `Φ₂ p₀` are linearly independent in `Coord5`, hence some 2×2 minor is nonzero
  let v₁ : S.M → Coord5 := fun p => (tr (TotalSpace.mk' Coord5 p (S.Φ₁ p))).2
  let v₂ : S.M → Coord5 := fun p => (tr (TotalSpace.mk' Coord5 p (S.Φ₂ p))).2
  have hv₁_cont : ContinuousAt v₁ p₀ :=
    ((Bundle.contMDiffAt_section p₀).mp ((Φ₁_smooth S) p₀)).continuousAt
  have hv₂_cont : ContinuousAt v₂ p₀ :=
    ((Bundle.contMDiffAt_section p₀).mp ((Φ₂_smooth S) p₀)).continuousAt
  have hlin0 : ∀ c : Fin 2 → ℝ, c 0 • v₁ p₀ + c 1 • v₂ p₀ = 0 → c = 0 := by
    intro c hc
    apply hp₀.2 c
    have htr0 := mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p₀
    let e := tr.continuousLinearEquivAt ℝ p₀ htr0
    apply e.injective
    rw [map_add, map_smul, map_smul, map_zero]
    exact hc
  -- Gram determinant of `v₁, v₂` in standard Euclidean dot product on `Coord5` is positive at `p₀`
  let dot5 : Coord5 → Coord5 → ℝ := fun a b => ∑ i : Fin 5, a i * b i
  let gdet : S.M → ℝ := fun p =>
    dot5 (v₁ p) (v₁ p) * dot5 (v₂ p) (v₂ p) - (dot5 (v₁ p) (v₂ p)) ^ 2
  have hgdet_cont : ContinuousAt gdet p₀ := by
    have hd : ∀ (f g : S.M → Coord5), ContinuousAt f p₀ → ContinuousAt g p₀ →
        ContinuousAt (fun p => dot5 (f p) (g p)) p₀ := by
      intro f g hf hg
      have hterm : ∀ i : Fin 5, ContinuousAt (fun p => f p i * g p i) p₀ := fun i =>
        ((continuous_apply i).continuousAt.comp hf).mul ((continuous_apply i).continuousAt.comp hg)
      have hexp : (fun p => dot5 (f p) (g p)) = fun p =>
          f p 0 * g p 0 + f p 1 * g p 1 + f p 2 * g p 2 + f p 3 * g p 3 + f p 4 * g p 4 := by
        funext p; simp [dot5, Fin.sum_univ_five]
      rw [hexp]
      exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)
    exact ((hd v₁ v₁ hv₁_cont hv₁_cont).mul (hd v₂ v₂ hv₂_cont hv₂_cont)).sub
      ((hd v₁ v₂ hv₁_cont hv₂_cont).pow 2)
  have hgdet_pos : 0 < gdet p₀ := by
    have hv1_ne : v₁ p₀ ≠ 0 := by
      intro h0
      have hc := hlin0 ![1, 0] (by simp [h0])
      exact one_ne_zero (congrFun hc 0)
    have hd1_pos : 0 < dot5 (v₁ p₀) (v₁ p₀) := by
      have hne : ∃ i : Fin 5, v₁ p₀ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv1_ne (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hsum_ge : v₁ p₀ i * v₁ p₀ i ≤ ∑ j : Fin 5, v₁ p₀ j * v₁ p₀ j :=
        Finset.single_le_sum (f := fun j => v₁ p₀ j * v₁ p₀ j)
          (fun j _ => mul_self_nonneg (v₁ p₀ j)) (Finset.mem_univ i)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi) hsum_ge
    let t : ℝ := dot5 (v₁ p₀) (v₂ p₀) / dot5 (v₁ p₀) (v₁ p₀)
    let w : Coord5 := (-t) • v₁ p₀ + (1 : ℝ) • v₂ p₀
    have hw_ne : w ≠ 0 := by
      intro h0
      have hc := hlin0 ![-t, 1] (by simpa [w] using h0)
      exact one_ne_zero (congrFun hc 1)
    have hdw_pos : 0 < dot5 w w := by
      have hne : ∃ i : Fin 5, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (f := fun j => w j * w j)
          (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i))
    have hident : dot5 (v₁ p₀) (v₁ p₀) * dot5 w w = gdet p₀ := by
      have hw_exp : dot5 w w = t ^ 2 * dot5 (v₁ p₀) (v₁ p₀) -
          2 * t * dot5 (v₁ p₀) (v₂ p₀) + dot5 (v₂ p₀) (v₂ p₀) := by
        simp only [dot5, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul]
        have h1 : ∑ i : Fin 5, (- (t * v₁ p₀ i) + v₂ p₀ i) * (- (t * v₁ p₀ i) + v₂ p₀ i) =
            ∑ i : Fin 5, (t ^ 2 * (v₁ p₀ i * v₁ p₀ i) - 2 * t * (v₁ p₀ i * v₂ p₀ i) +
              v₂ p₀ i * v₂ p₀ i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hw_exp]
      dsimp only [t, gdet]
      field_simp [hd1_pos.ne']
      ring
    nlinarith
  have hgdet_ev : ∀ᶠ p in 𝓝 p₀, 0 < gdet p := hgdet_cont.eventually (Ioi_mem_nhds hgdet_pos)
  filter_upwards [hExt, hbase, hgdet_ev] with p hpExt hpBase hpDet
  refine ⟨hpExt, fun c hc => ?_⟩
  let e := tr.continuousLinearEquivAt ℝ p hpBase
  have hc' : c 0 • v₁ p + c 1 • v₂ p = 0 := by
    have := congrArg e hc
    rw [map_add, map_smul, map_smul, map_zero] at this
    exact this
  have h1 : c 0 * dot5 (v₁ p) (v₁ p) + c 1 * dot5 (v₁ p) (v₂ p) = 0 := by
    have : dot5 (v₁ p) (c 0 • v₁ p + c 1 • v₂ p) = 0 := by rw [hc']; simp [dot5]
    simp only [dot5, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have hsum : ∑ i : Fin 5, v₁ p i * (c 0 * v₁ p i + c 1 * v₂ p i) =
        c 0 * ∑ i : Fin 5, v₁ p i * v₁ p i + c 1 * ∑ i : Fin 5, v₁ p i * v₂ p i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h2 : c 0 * dot5 (v₁ p) (v₂ p) + c 1 * dot5 (v₂ p) (v₂ p) = 0 := by
    have : dot5 (v₂ p) (c 0 • v₁ p + c 1 • v₂ p) = 0 := by rw [hc']; simp [dot5]
    simp only [dot5, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have hsum : ∑ i : Fin 5, v₂ p i * (c 0 * v₁ p i + c 1 * v₂ p i) =
        c 0 * ∑ i : Fin 5, v₁ p i * v₂ p i + c 1 * ∑ i : Fin 5, v₂ p i * v₂ p i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hc0 : c 0 * gdet p = 0 := by
    dsimp only [gdet]
    linear_combination dot5 (v₂ p) (v₂ p) * h1 - dot5 (v₁ p) (v₂ p) * h2
  have hc1 : c 1 * gdet p = 0 := by
    dsimp only [gdet]
    linear_combination -dot5 (v₁ p) (v₂ p) * h1 + dot5 (v₁ p) (v₁ p) * h2
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hpDet.ne'
  · exact (mul_eq_zero.mp hc1).resolve_right hpDet.ne'

/-! ## Section 3b: Lie-Bracket and Covariant Commutation of Commuting Flows -/

/-- Helper: convert `ContMDiffAt` on a product of normed spaces (with `prodChartedSpace`)
to ordinary `ContDiffAt`. -/
private theorem contDiffAt_of_contMDiffAt_prod
    {E₁ E₂ E' : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E₁ × E₂ → E'} {x : E₁ × E₂}
    (hf : ContMDiffAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E') ∞ f x) :
    ContDiffAt ℝ ∞ f x := by
  let id_map : E₁ × E₂ → E₁ × E₂ := fun z => (z.1, z.2)
  have h1 : @ContMDiff ℝ _ (E₁ × E₂) _ _ (E₁ × E₂) _ 𝓘(ℝ, E₁ × E₂) (E₁ × E₂) _
      (chartedSpaceSelf (E₁ × E₂)) E₁ _ _ E₁ _ 𝓘(ℝ, E₁) E₁ _ (chartedSpaceSelf E₁) ∞ Prod.fst :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have h2 : @ContMDiff ℝ _ (E₁ × E₂) _ _ (E₁ × E₂) _ 𝓘(ℝ, E₁ × E₂) (E₁ × E₂) _
      (chartedSpaceSelf (E₁ × E₂)) E₂ _ _ E₂ _ 𝓘(ℝ, E₂) E₂ _ (chartedSpaceSelf E₂) ∞ Prod.snd :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have hid : @ContMDiff ℝ _ (E₁ × E₂) _ _ (E₁ × E₂) _ 𝓘(ℝ, E₁ × E₂) (E₁ × E₂) _
      (chartedSpaceSelf (E₁ × E₂)) (E₁ × E₂) _ _ (ModelProd E₁ E₂) _
      (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (E₁ × E₂) _ (prodChartedSpace E₁ E₁ E₂ E₂) ∞ id_map :=
    h1.prodMk h2
  exact contMDiffAt_iff_contDiffAt.mp (hf.comp x hid.contMDiffAt)

/-- Helper: `fderiv` on a product of normed spaces agrees with `mfderiv` wrt `prodChartedSpace`. -/
private theorem fderiv_eq_mfderiv_prod
    {E₁ E₂ E' : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E₁ × E₂ → E'} {x : E₁ × E₂}
    (_hf : MDifferentiableAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E') f x) :
    fderiv ℝ f x = mfderiv (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E') f x := by
  change fderiv ℝ f x =
    @mfderiv ℝ _ (E₁ × E₂) _ _ (ModelProd E₁ E₂) _ (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (E₁ × E₂) _
      (prodChartedSpace E₁ E₁ E₂ E₂) E' _ _ E' _ 𝓘(ℝ, E') E' _ (chartedSpaceSelf E') f x
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  ext v <;> rfl

/-- Two smooth commuting 1-parameter flows on `S.M` have vanishing manifold Lie bracket
`[X, Y] = 0` everywhere (via Schwarz's theorem in a chart). -/
theorem mlieBracket_eq_zero_of_commuting_flows (S : SmoothVacuumBlackHoleExterior)
    (Ψ₁ Ψ₂ : ℝ → S.M → S.M)
    (hSm₁ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ₁ x.1 x.2))
    (hSm₂ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ₂ x.1 x.2))
    (hZero₁ : ∀ p, Ψ₁ 0 p = p) (hZero₂ : ∀ p, Ψ₂ 0 p = p)
    (hAdd₁ : ∀ a b p, Ψ₁ (a + b) p = Ψ₁ a (Ψ₁ b p))
    (hAdd₂ : ∀ a b p, Ψ₂ (a + b) p = Ψ₂ a (Ψ₂ b p))
    (hComm : ∀ s t p, Ψ₁ s (Ψ₂ t p) = Ψ₂ t (Ψ₁ s p))
    (X Y : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M)
    (hGen₁ : ∀ p, X p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Ψ₁ s p) 0 (1 : ℝ))
    (hGen₂ : ∀ p, Y p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => Ψ₂ t p) 0 (1 : ℝ))
    (p : S.M) :
    VectorField.mlieBracket 𝓘(ℝ, Coord5) X Y p = 0 := by
  let I₅ := 𝓘(ℝ, Coord5)
  let c := chartAt Coord5 p
  have hc : c ∈ IsManifold.maximalAtlas I₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas p
  have hpc : p ∈ c.source := mem_chart_source Coord5 p
  have hX_sm := flowGenerator_smooth S Ψ₁ hSm₁ hZero₁ X hGen₁
  have hY_sm := flowGenerator_smooth S Ψ₂ hSm₂ hZero₂ Y hGen₂
  -- Push `X, Y` forward into `Coord5` via `c.symm`
  let Xc : Coord5 → Coord5 := fun z =>
    mfderiv I₅ I₅ (c : S.M → Coord5) (c.symm z) (X (c.symm z))
  let Yc : Coord5 → Coord5 := fun z =>
    mfderiv I₅ I₅ (c : S.M → Coord5) (c.symm z) (Y (c.symm z))
  have hXc_sm : ContDiffAt ℝ ∞ Xc (c p) := by
    have h1 : ContMDiffAt I₅ I₅ ∞ (fun z : Coord5 =>
        (tangentMap I₅ I₅ (c : S.M → Coord5)
          (TotalSpace.mk' Coord5 (c.symm z) (X (c.symm z)))).2) (c p) := by
      have hcs : ContMDiffAt I₅ I₅ ∞ (c.symm : Coord5 → S.M) (c p) :=
        contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hpc)
      have hXc_tb : ContMDiffAt I₅ I₅.tangent ∞
          (fun z : Coord5 => TotalSpace.mk' Coord5 (c.symm z) (X (c.symm z))) (c p) :=
        (hX_sm (c.symm (c p))).comp (c p) hcs
      have hc_tb : ContMDiffAt I₅.tangent I₅.tangent ∞ (tangentMap I₅ I₅ (c : S.M → Coord5))
          (TotalSpace.mk' Coord5 (c.symm (c p)) (X (c.symm (c p)))) :=
        (contMDiffAt_of_mem_maximalAtlas hc (by rw [c.left_inv hpc]; exact hpc)).contMDiffAt_tangentMap
          (by simp)
      exact (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 I₅).contMDiffAt.comp
        (c p) (hc_tb.comp (c p) hXc_tb)
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hYc_sm : ContDiffAt ℝ ∞ Yc (c p) := by
    have h1 : ContMDiffAt I₅ I₅ ∞ (fun z : Coord5 =>
        (tangentMap I₅ I₅ (c : S.M → Coord5)
          (TotalSpace.mk' Coord5 (c.symm z) (Y (c.symm z)))).2) (c p) := by
      have hcs : ContMDiffAt I₅ I₅ ∞ (c.symm : Coord5 → S.M) (c p) :=
        contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hpc)
      have hYc_tb : ContMDiffAt I₅ I₅.tangent ∞
          (fun z : Coord5 => TotalSpace.mk' Coord5 (c.symm z) (Y (c.symm z))) (c p) :=
        (hY_sm (c.symm (c p))).comp (c p) hcs
      have hc_tb : ContMDiffAt I₅.tangent I₅.tangent ∞ (tangentMap I₅ I₅ (c : S.M → Coord5))
          (TotalSpace.mk' Coord5 (c.symm (c p)) (Y (c.symm (c p)))) :=
        (contMDiffAt_of_mem_maximalAtlas hc (by rw [c.left_inv hpc]; exact hpc)).contMDiffAt_tangentMap
          (by simp)
      exact (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 I₅).contMDiffAt.comp
        (c p) (hc_tb.comp (c p) hYc_tb)
    exact contMDiffAt_iff_contDiffAt.mp h1
  -- Pullback `Xc, Yc` along `c` agrees with `X, Y` near `p`
  have hpullX : VectorField.mpullback I₅ I₅ (c : S.M → Coord5) Xc =ᶠ[𝓝 p] X := by
    filter_upwards [c.open_source.mem_nhds hpc] with q hq
    apply (AtlasChart.deriv_invertible c hc hq).injective
    change mfderiv I₅ I₅ (c : S.M → Coord5) q
      ((mfderiv I₅ I₅ (c : S.M → Coord5) q).inverse (Xc (c q))) =
      mfderiv I₅ I₅ (c : S.M → Coord5) q (X q)
    rw [(AtlasChart.deriv_invertible c hc hq).self_apply_inverse]
    have haux : ∀ {r : S.M}, r = q →
        mfderiv I₅ I₅ (c : S.M → Coord5) r (X r) = mfderiv I₅ I₅ (c : S.M → Coord5) q (X q) := by
      rintro _ rfl; rfl
    exact haux (c.left_inv hq)
  have hpullY : VectorField.mpullback I₅ I₅ (c : S.M → Coord5) Yc =ᶠ[𝓝 p] Y := by
    filter_upwards [c.open_source.mem_nhds hpc] with q hq
    apply (AtlasChart.deriv_invertible c hc hq).injective
    change mfderiv I₅ I₅ (c : S.M → Coord5) q
      ((mfderiv I₅ I₅ (c : S.M → Coord5) q).inverse (Yc (c q))) =
      mfderiv I₅ I₅ (c : S.M → Coord5) q (Y q)
    rw [(AtlasChart.deriv_invertible c hc hq).self_apply_inverse]
    have haux : ∀ {r : S.M}, r = q →
        mfderiv I₅ I₅ (c : S.M → Coord5) r (Y r) = mfderiv I₅ I₅ (c : S.M → Coord5) q (Y q) := by
      rintro _ rfl; rfl
    exact haux (c.left_inv hq)
  -- Reduce `[X, Y](p) = 0` to coordinate Lie bracket `lieBracket ℝ Xc Yc (c p) = 0`
  have : IsManifold I₅ (minSmoothness ℝ 2) S.M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₅ 2 S.M)
  have hbr_eq : VectorField.mlieBracket I₅ X Y p =
      (mfderiv I₅ I₅ (c : S.M → Coord5) p).inverse
        ((VectorField.lieBracket ℝ Xc Yc (c p) : Coord5)) := by
    rw [← hpullX.mlieBracket_vectorField_eq hpullY (I := I₅)]
    have hnat := VectorField.mpullback_mlieBracket (I := I₅) (I' := I₅) (f := (c : S.M → Coord5))
      (V := Xc) (W := Yc)
      (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hXc_sm |>.mdifferentiableAt (by simp))
      (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hYc_sm |>.mdifferentiableAt (by simp))
      (contMDiffAt_of_mem_maximalAtlas hc hpc) (by simp)
    rw [← hnat, ← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
    rfl
  rw [hbr_eq]
  suffices hzero : (VectorField.lieBracket ℝ Xc Yc (c p) : Coord5) = 0 by
    rw [hzero, map_zero]
  -- Consider `F : ℝ × ℝ → Coord5`, `F (s, t) = c (Ψ₁ s (Ψ₂ t p))`
  let G : ℝ × ℝ → S.M := fun z => Ψ₁ z.1 (Ψ₂ z.2 p)
  let F : ℝ × ℝ → Coord5 := fun z => c (G z)
  have hG_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I₅ ∞ G :=
    hSm₁.comp (contMDiff_fst.prodMk (hSm₂.comp (contMDiff_snd.prodMk contMDiff_const)))
  have hG0 : G (0, 0) = p := by simp [G, hZero₁, hZero₂]
  have hG_mem : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), G z ∈ c.source :=
    hG_sm.continuous.continuousAt.eventually (by rw [hG0]; exact c.open_source.mem_nhds hpc)
  have hF_sm : ContDiffAt ℝ ∞ F (0, 0) :=
    contDiffAt_of_contMDiffAt_prod
      ((contMDiffAt_of_mem_maximalAtlas hc (hG0.symm ▸ hpc)).comp ((0 : ℝ), (0 : ℝ))
        (hG_sm.contMDiffAt (x := ((0 : ℝ), (0 : ℝ)))))
  -- Partial derivatives of `F` near `(0, 0)`
  have hF_ds : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)),
      fderiv ℝ F z (1, 0) = Xc (F z) := by
    filter_upwards [hG_mem] with z hz
    have hcomp : (fun s => F (s, z.2)) = (c : S.M → Coord5) ∘ (fun u => Ψ₁ u (G z)) ∘ (fun s => s - z.1) := by
      funext s
      simp only [Function.comp_apply, F, G, ← hAdd₁, sub_add_cancel]
    have h1 : fderiv ℝ F z (1, 0) = fderiv ℝ (fun s => F (s, z.2)) z.1 1 := by
      have hdF : DifferentiableAt ℝ F z :=
        (contDiffAt_of_contMDiffAt_prod
          ((contMDiffAt_of_mem_maximalAtlas hc hz).comp z (hG_sm.contMDiffAt (x := z)))).differentiableAt (by simp)
      have hpair : HasFDerivAt (fun s : ℝ => (s, z.2))
          (ContinuousLinearMap.inl ℝ ℝ ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      have hfd := (hdF.hasFDerivAt.comp z.1 hpair).fderiv
      exact (congrArg (fun L => L 1) hfd).symm
    rw [h1, hcomp]
    have hd_sub : HasFDerivAt (fun s : ℝ => s - z.1) (ContinuousLinearMap.id ℝ ℝ) z.1 :=
      (hasFDerivAt_id z.1).sub_const z.1
    have hd_orb : MDifferentiableAt 𝓘(ℝ, ℝ) I₅ (fun u => Ψ₁ u (G z)) (z.1 - z.1) :=
      (hSm₁.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    have hd_c : MDifferentiableAt I₅ I₅ (c : S.M → Coord5) (Ψ₁ (z.1 - z.1) (G z)) := by
      rw [sub_self, hZero₁]
      exact (contMDiffAt_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)
    have hm : mfderiv 𝓘(ℝ, ℝ) I₅ ((c : S.M → Coord5) ∘ (fun u => Ψ₁ u (G z)) ∘ (fun s => s - z.1)) z.1 (1 : ℝ) =
        Xc (F z) := by
      have hassoc : (c : S.M → Coord5) ∘ (fun u => Ψ₁ u (G z)) ∘ (fun s => s - z.1) =
          ((c : S.M → Coord5) ∘ fun u => Ψ₁ u (G z)) ∘ (fun s => s - z.1) := rfl
      have hc1 := mfderiv_comp_apply (f := fun s : ℝ => s - z.1) z.1 (hd_c.comp (z.1 - z.1) hd_orb)
        hd_sub.differentiableAt.mdifferentiableAt (1 : ℝ)
      have hc2 := mfderiv_comp_apply (z.1 - z.1) hd_c hd_orb
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - z.1) z.1 (1 : ℝ))
      rw [hassoc, hc1, hc2]
      have hsub1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - z.1) z.1 (1 : ℝ) = (1 : ℝ) := by
        rw [mfderiv_eq_fderiv, hd_sub.fderiv]; rfl
      rw [hsub1, sub_self]
      have hgen_eq : @Eq Coord5 (mfderiv 𝓘(ℝ, ℝ) I₅ (fun u => Ψ₁ u (G z)) 0 (1 : ℝ)) (X (G z)) :=
        (hGen₁ (G z)).symm
      have haux : ∀ {r : S.M} (hr : r = G z) (v : TangentSpace I₅ r),
          @Eq Coord5 v (X (G z)) →
          mfderiv I₅ I₅ (c : S.M → Coord5) r v = Xc (F z) := by
        intro r hr v hv
        subst r
        have hv' : v = X (G z) := hv
        rw [hv']
        change mfderiv I₅ I₅ (c : S.M → Coord5) (G z) (X (G z)) =
          mfderiv I₅ I₅ (c : S.M → Coord5) (c.symm (c (G z))) (X (c.symm (c (G z))))
        rw [c.left_inv hz]
      exact haux (hZero₁ (G z)) _ hgen_eq
    rw [mfderiv_eq_fderiv] at hm
    exact hm
  have hF_dt : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)),
      fderiv ℝ F z (0, 1) = Yc (F z) := by
    filter_upwards [hG_mem] with z hz
    have hcomp : (fun t => F (z.1, t)) = (c : S.M → Coord5) ∘ (fun u => Ψ₂ u (G z)) ∘ (fun t => t - z.2) := by
      funext t
      simp only [Function.comp_apply, F, G, hComm, ← hAdd₂, sub_add_cancel]
    have h1 : fderiv ℝ F z (0, 1) = fderiv ℝ (fun t => F (z.1, t)) z.2 1 := by
      have hdF : DifferentiableAt ℝ F z :=
        (contDiffAt_of_contMDiffAt_prod
          ((contMDiffAt_of_mem_maximalAtlas hc hz).comp z (hG_sm.contMDiffAt (x := z)))).differentiableAt (by simp)
      have hpair : HasFDerivAt (fun t : ℝ => (z.1, t))
          (ContinuousLinearMap.inr ℝ ℝ ℝ) z.2 :=
        (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
      have hfd := (hdF.hasFDerivAt.comp z.2 hpair).fderiv
      exact (congrArg (fun L => L 1) hfd).symm
    rw [h1, hcomp]
    have hd_sub : HasFDerivAt (fun t : ℝ => t - z.2) (ContinuousLinearMap.id ℝ ℝ) z.2 :=
      (hasFDerivAt_id z.2).sub_const z.2
    have hd_orb : MDifferentiableAt 𝓘(ℝ, ℝ) I₅ (fun u => Ψ₂ u (G z)) (z.2 - z.2) :=
      (hSm₂.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    have hd_c : MDifferentiableAt I₅ I₅ (c : S.M → Coord5) (Ψ₂ (z.2 - z.2) (G z)) := by
      rw [sub_self, hZero₂]
      exact (contMDiffAt_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)
    have hm : mfderiv 𝓘(ℝ, ℝ) I₅ ((c : S.M → Coord5) ∘ (fun u => Ψ₂ u (G z)) ∘ (fun t => t - z.2)) z.2 (1 : ℝ) =
        Yc (F z) := by
      have hassoc : (c : S.M → Coord5) ∘ (fun u => Ψ₂ u (G z)) ∘ (fun t => t - z.2) =
          ((c : S.M → Coord5) ∘ fun u => Ψ₂ u (G z)) ∘ (fun t => t - z.2) := rfl
      have hc1 := mfderiv_comp_apply (f := fun t : ℝ => t - z.2) z.2 (hd_c.comp (z.2 - z.2) hd_orb)
        hd_sub.differentiableAt.mdifferentiableAt (1 : ℝ)
      have hc2 := mfderiv_comp_apply (z.2 - z.2) hd_c hd_orb
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - z.2) z.2 (1 : ℝ))
      rw [hassoc, hc1, hc2]
      have hsub1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - z.2) z.2 (1 : ℝ) = (1 : ℝ) := by
        rw [mfderiv_eq_fderiv, hd_sub.fderiv]; rfl
      rw [hsub1, sub_self]
      have hgen_eq : @Eq Coord5 (mfderiv 𝓘(ℝ, ℝ) I₅ (fun u => Ψ₂ u (G z)) 0 (1 : ℝ)) (Y (G z)) :=
        (hGen₂ (G z)).symm
      have haux : ∀ {r : S.M} (hr : r = G z) (v : TangentSpace I₅ r),
          @Eq Coord5 v (Y (G z)) →
          mfderiv I₅ I₅ (c : S.M → Coord5) r v = Yc (F z) := by
        intro r hr v hv
        subst r
        have hv' : v = Y (G z) := hv
        rw [hv']
        change mfderiv I₅ I₅ (c : S.M → Coord5) (G z) (Y (G z)) =
          mfderiv I₅ I₅ (c : S.M → Coord5) (c.symm (c (G z))) (Y (c.symm (c (G z))))
        rw [c.left_inv hz]
      exact haux (hZero₂ (G z)) _ hgen_eq
    rw [mfderiv_eq_fderiv] at hm
    exact hm
  -- Differentiate both identities at `(0, 0)` and apply Schwarz symmetry of `fderiv (fderiv F)`
  have hF0 : F (0, 0) = c p := by simp [F, hG0]
  have hds0 : fderiv ℝ F (0, 0) (1, 0) = Xc (c p) := by
    simpa [hF0] using hF_ds.self_of_nhds
  have hdt0 : fderiv ℝ F (0, 0) (0, 1) = Yc (c p) := by
    simpa [hF0] using hF_dt.self_of_nhds
  have hd_F : DifferentiableAt ℝ F (0, 0) := hF_sm.differentiableAt (by simp)
  have hd_fF : DifferentiableAt ℝ (fderiv ℝ F) (0, 0) :=
    ((hF_sm.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) :=
    (hF_sm.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hlhs : fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0) = fderiv ℝ Xc (c p) (Yc (c p)) := by
    have h1 : fderiv ℝ (fun z => fderiv ℝ F z (1, 0)) (0, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0) := by
      have ha := (ContinuousLinearMap.apply ℝ Coord5 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (0, 0)
        hd_fF.hasFDerivAt
      exact (congrArg (fun L => L (0, 1)) ha.fderiv)
    have hF_ds' : (fun z => fderiv ℝ F z (1, 0)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (Xc ∘ F) := hF_ds
    rw [← h1, hF_ds'.fderiv_eq]
    have hXc_d : HasFDerivAt Xc (fderiv ℝ Xc (F (0, 0))) (F (0, 0)) := by
      rw [hF0]; exact (hXc_sm.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hXc_d.comp ((0 : ℝ), (0 : ℝ)) hd_F.hasFDerivAt).fderiv
    change fderiv ℝ (Xc ∘ F) (0, 0) (0, 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hF0, hdt0]
  have hrhs : fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) = fderiv ℝ Yc (c p) (Xc (c p)) := by
    have h1 : fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) (0, 0) (1, 0) =
        fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) := by
      have ha := (ContinuousLinearMap.apply ℝ Coord5 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (0, 0)
        hd_fF.hasFDerivAt
      exact (congrArg (fun L => L (1, 0)) ha.fderiv)
    have hF_dt' : (fun z => fderiv ℝ F z (0, 1)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (Yc ∘ F) := hF_dt
    rw [← h1, hF_dt'.fderiv_eq]
    have hYc_d : HasFDerivAt Yc (fderiv ℝ Yc (F (0, 0))) (F (0, 0)) := by
      rw [hF0]; exact (hYc_sm.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hYc_d.comp ((0 : ℝ), (0 : ℝ)) hd_F.hasFDerivAt).fderiv
    change fderiv ℝ (Yc ∘ F) (0, 0) (1, 0) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hF0, hds0]
  rw [hlhs, hrhs] at hsymm
  simp [VectorField.lieBracket, hsymm]

/-- Pairwise covariant commutation `D (K s) q (K r q) = D (K r) q (K s q)` for `K = ![T, Φ₁, Φ₂]`
and any torsion-free covariant derivative `D` on `S.M`. -/
theorem killing_comm_covariant (S : SmoothVacuumBlackHoleExterior)
    (D : CovariantDerivative 𝓘(ℝ, Coord5) Coord5 (TangentSpace 𝓘(ℝ, Coord5) : S.M → Type _))
    (ht : D.torsion = 0) (r s : Fin 3) (q : S.M) :
    let K : Fin 3 → PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M := ![S.T, S.Φ₁, S.Φ₂]
    D (K s) q (K r q) = D (K r) q (K s q) := by
  intro K
  have hsm : ∀ i : Fin 3, MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent (T% (K i)) q := fun i => by
    fin_cases i
    · exact (T_smooth S q).mdifferentiableAt (by simp)
    · exact (Φ₁_smooth S q).mdifferentiableAt (by simp)
    · exact (Φ₂_smooth S q).mdifferentiableAt (by simp)
  have hbr : VectorField.mlieBracket 𝓘(ℝ, Coord5) (K r) (K s) q = 0 := by
    have hTΦ₁ : VectorField.mlieBracket 𝓘(ℝ, Coord5) S.T S.Φ₁ q = 0 :=
      mlieBracket_eq_zero_of_commuting_flows S S.stationFlow (fun θ p => S.axialFlow θ 0 p)
        S.station_smooth
        (S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
        S.station_zero S.axial_zero S.station_add
        (fun a b p => by simpa using S.axial_add a 0 b 0 p)
        (fun s θ p => S.flow_comm s θ 0 p) S.T S.Φ₁ S.T_gen S.Φ₁_gen q
    have hTΦ₂ : VectorField.mlieBracket 𝓘(ℝ, Coord5) S.T S.Φ₂ q = 0 :=
      mlieBracket_eq_zero_of_commuting_flows S S.stationFlow (fun θ p => S.axialFlow 0 θ p)
        S.station_smooth
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
        S.station_zero S.axial_zero S.station_add
        (fun a b p => by simpa using S.axial_add 0 a 0 b p)
        (fun s θ p => S.flow_comm s 0 θ p) S.T S.Φ₂ S.T_gen S.Φ₂_gen q
    have hΦ₁Φ₂ : VectorField.mlieBracket 𝓘(ℝ, Coord5) S.Φ₁ S.Φ₂ q = 0 :=
      mlieBracket_eq_zero_of_commuting_flows S (fun θ p => S.axialFlow θ 0 p)
        (fun θ p => S.axialFlow 0 θ p)
        (S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
        S.axial_zero S.axial_zero
        (fun a b p => by simpa using S.axial_add a 0 b 0 p)
        (fun a b p => by simpa using S.axial_add 0 a 0 b p)
        (fun a b p => by rw [← S.axial_add, ← S.axial_add, add_zero, zero_add, zero_add, add_zero])
        S.Φ₁ S.Φ₂ S.Φ₁_gen S.Φ₂_gen q
    fin_cases r <;> fin_cases s
    · exact congrFun (VectorField.mlieBracket_self (I := 𝓘(ℝ, Coord5)) (V := S.T)) q
    · exact hTΦ₁
    · exact hTΦ₂
    · change VectorField.mlieBracket 𝓘(ℝ, Coord5) S.Φ₁ S.T q = 0
      rw [VectorField.mlieBracket_swap, Pi.neg_apply, hTΦ₁, neg_zero]
    · exact congrFun (VectorField.mlieBracket_self (I := 𝓘(ℝ, Coord5)) (V := S.Φ₁)) q
    · exact hΦ₁Φ₂
    · change VectorField.mlieBracket 𝓘(ℝ, Coord5) S.Φ₂ S.T q = 0
      rw [VectorField.mlieBracket_swap, Pi.neg_apply, hTΦ₂, neg_zero]
    · change VectorField.mlieBracket 𝓘(ℝ, Coord5) S.Φ₂ S.Φ₁ q = 0
      rw [VectorField.mlieBracket_swap, Pi.neg_apply, hΦ₁Φ₂, neg_zero]
    · exact congrFun (VectorField.mlieBracket_self (I := 𝓘(ℝ, Coord5)) (V := S.Φ₂)) q
  have ht0 := D.torsion_eq_zero_iff.mp ht (hsm r) (hsm s)
  rw [hbr] at ht0
  exact sub_eq_zero.mp ht0

/-! ## Section 4: Smooth Embeddings and Pullback Riemannian Metrics `gSlice` & `gH` -/

/-- A map into a smoothly embedded submanifold is `C^∞` at `z₀` whenever its composition with
the smooth embedding is `C^∞` at `z₀`. -/
theorem contMDiffAt_of_comp_smoothEmbedding
    {EZ HZ EX EM Z X M : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX] [FiniteDimensional ℝ EX]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
    [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X]
    [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    {f : X → M} (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, EX) 𝓘(ℝ, EM) ∞ f)
    {g : Z → X} {z₀ : Z}
    (hcomp : ContMDiffAt IZ 𝓘(ℝ, EM) ∞ (f ∘ g) z₀) :
    ContMDiffAt IZ 𝓘(ℝ, EX) ∞ g z₀ :=
  (ContMDiffAt.iff_comp_isImmersionAt (hf.isImmersion.isImmersionAt (g z₀))).mpr
    ⟨hf.isEmbedding.continuousAt_iff.mpr hcomp.continuousAt, hcomp⟩

/-- Smooth bilinear composition `C ∘ (L, L)` on a smooth manifold. -/
private theorem smooth_bilinearComp_manifold
    {EX EM B : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX] [FiniteDimensional ℝ EX]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace B] [ChartedSpace EX B] [IsManifold 𝓘(ℝ, EX) ∞ B]
    (C : B → EM →L[ℝ] EM →L[ℝ] ℝ) (L : B → EX →L[ℝ] EM) (p : B)
    (hC : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ) ∞ C p)
    (hL : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EX →L[ℝ] EM) ∞ L p) :
    ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EX →L[ℝ] EX →L[ℝ] ℝ) ∞
      (fun q => (C q).bilinearComp (L q) (L q)) p := by
  let flip₁ : (EX →L[ℝ] EM →L[ℝ] ℝ) →L[ℝ] (EM →L[ℝ] EX →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ EX EM ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let flip₂ : (EX →L[ℝ] EX →L[ℝ] ℝ) →L[ℝ] (EX →L[ℝ] EX →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ EX EX ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf₁ : ∀ x, ContMDiffAt 𝓘(ℝ, EX →L[ℝ] EM →L[ℝ] ℝ) 𝓘(ℝ, EM →L[ℝ] EX →L[ℝ] ℝ) ∞ flip₁ x :=
    fun x => (show ContDiff ℝ ∞ (fun y : EX →L[ℝ] EM →L[ℝ] ℝ => flip₁ y) by fun_prop).contDiffAt.contMDiffAt
  have hf₂ : ∀ x, ContMDiffAt 𝓘(ℝ, EX →L[ℝ] EX →L[ℝ] ℝ) 𝓘(ℝ, EX →L[ℝ] EX →L[ℝ] ℝ) ∞ flip₂ x :=
    fun x => (show ContDiff ℝ ∞ (fun y : EX →L[ℝ] EX →L[ℝ] ℝ => flip₂ y) by fun_prop).contDiffAt.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EX →L[ℝ] EM →L[ℝ] ℝ) ∞
      (fun q => (C q).comp (L q)) p := hC.clm_comp hL
  have h2 : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EM →L[ℝ] EX →L[ℝ] ℝ) ∞
      (fun q => ((C q).comp (L q)).flip) p := (hf₁ _).comp p h1
  have h3 : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EX →L[ℝ] EX →L[ℝ] ℝ) ∞
      (fun q => (((C q).comp (L q)).flip).comp (L q)) p := h2.clm_comp hL
  exact (hf₂ _).comp p h3

/-- Pull back the ambient Lorentzian metric `S.g` along any smooth spacelike map `f : B → S.M`
to obtain a smooth Riemannian `PseudoRiemannianMetric` on `B`. -/
def pullbackRiemannianMetric (S : SmoothVacuumBlackHoleExterior)
    {EX B : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX] [FiniteDimensional ℝ EX]
    [TopologicalSpace B] [ChartedSpace EX B] [IsManifold 𝓘(ℝ, EX) ∞ B]
    (f : B → S.M) (hf : ContMDiff 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) ∞ f)
    (hpos : ∀ q : B, ∀ v : TangentSpace 𝓘(ℝ, EX) q, v ≠ 0 →
      0 < S.g.sliceFlat 𝓘(ℝ, EX) f q v v) :
    PseudoRiemannianMetric 𝓘(ℝ, EX) B where
  form q := (S.g.form (f q)).bilinearComp
    (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q) (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q)
  smooth_form := by
    intro p
    rw [Bundle.contMDiffAt_section]
    let t := trivializationAt EX (TangentSpace 𝓘(ℝ, EX)) p
    let u := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (f p)
    let C : B → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ := fun q =>
      ContinuousLinearMap.inCoordinates Coord5 (TangentSpace 𝓘(ℝ, Coord5))
        (Coord5 →L[ℝ] ℝ) (fun r : S.M => TangentSpace 𝓘(ℝ, Coord5) r →L[ℝ] ℝ)
        (f p) (f q) (f p) (f q) (S.g.form (f q))
    let L : B → EX →L[ℝ] Coord5 :=
      inTangentCoordinates 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) id f (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f) p
    have hC : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) ∞ C p :=
      (((contMDiffAt_hom_bundle _).mp (S.g.smooth_form (f p))).2).comp p hf.contMDiffAt
    have hL : ContMDiffAt 𝓘(ℝ, EX) 𝓘(ℝ, EX →L[ℝ] Coord5) ∞ L p :=
      hf.contMDiffAt.mfderiv_const (m := ∞) (by simp)
    refine (smooth_bilinearComp_manifold C L p hC hL).congr_of_eventuallyEq ?_
    filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EX (TangentSpace 𝓘(ℝ, EX)) p),
      hf.continuous.continuousAt.eventually
        (u.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (f p)))] with q hq hu
    ext a b
    change (ContinuousLinearMap.inCoordinates EX (TangentSpace 𝓘(ℝ, EX)) (EX →L[ℝ] ℝ)
      (fun r : B => TangentSpace 𝓘(ℝ, EX) r →L[ℝ] ℝ) p q p q
      ((S.g.form (f q)).bilinearComp (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q)
        (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q))) a b = _
    rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : B => ℝ) p).baseSet from trivial)]
    simp only [C, ContinuousLinearMap.bilinearComp_apply]
    rw [inCoordinates_apply_eq₂ hu hu
      (show f q ∈ (trivializationAt ℝ (fun _ : S.M => ℝ) (f p)).baseSet from trivial)]
    let eJ := t.continuousLinearEquivAt ℝ q hq
    let eI := u.continuousLinearEquivAt ℝ (f q) hu
    have hl : ∀ v : EX, L q v = eI (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q (eJ.symm v)) := fun v => by
      unfold L inTangentCoordinates
      change (ContinuousLinearMap.inCoordinates EX (TangentSpace 𝓘(ℝ, EX)) Coord5
        (TangentSpace 𝓘(ℝ, Coord5)) p q (f p) (f q) (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q)) v = _
      rw [ContinuousLinearMap.inCoordinates_eq hq hu]
      rfl
    rw [hl a, hl b]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    have tj : ∀ v : EX, t.symm q v = eJ.symm v := fun v => by
      rw [← Trivialization.symmL_apply (R := ℝ) t hq,
        ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]
      rfl
    have ti : ∀ v : Coord5, u.symm (f q) v = eI.symm v := fun v => by
      rw [← Trivialization.symmL_apply (R := ℝ) u hu,
        ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) u hu]
      rfl
    rw [tj, tj, ti, ti, eI.symm_apply_apply, eI.symm_apply_apply]
  symmetric q u v := S.g.symmetric (f q) _ _
  nondegenerate q u v h := by
    by_contra hne
    have hdiff : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos' := hpos q (u - v) hdiff
    have h0 : ((S.g.form (f q)).bilinearComp
        (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q) (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, Coord5) f q))
        (u - v) (u - v) = 0 := by
      have hu := congrArg (fun K : TangentSpace 𝓘(ℝ, EX) q →L[ℝ] ℝ => K (u - v)) h
      conv_lhs => arg 1; rw [map_sub]
      rw [sub_apply]
      exact sub_eq_zero.mpr hu
    exact hpos'.ne' h0

/-- Smooth induced Riemannian metric on `S.SliceInt`. -/
def gSlice (S : SmoothVacuumBlackHoleExterior) :
    PseudoRiemannianMetric 𝓘(ℝ, Coord4) S.SliceInt :=
  pullbackRiemannianMetric S S.sliceMarking.map S.sliceMarking.embedded.contMDiff
    S.sliceMarking.spacelike

theorem gSlice_pos (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt)
    {v : TangentSpace 𝓘(ℝ, Coord4) q} (hv : v ≠ 0) :
    0 < (gSlice S).form q v v := by
  simpa only [gSlice, pullbackRiemannianMetric, LorentzianMetric.sliceFlat,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply] using
    S.sliceMarking.spacelike q v hv

/-- Inclusion `q ↦ (0, q)` of `S.H` into `HorizonCylinder S.H`. -/
def horizonZero (S : SmoothVacuumBlackHoleExterior) (q : S.H) : HorizonCylinder S.H :=
  ((0 : ℝ), q)

/-- Projection `(ρ, q) ↦ q` from `HorizonCylinder S.H` to `S.H`. -/
def horizonSnd (S : SmoothVacuumBlackHoleExterior) (x : HorizonCylinder S.H) : S.H :=
  x.2

/-- Smooth inclusion `q ↦ (0, q)` of `S.H` into `HorizonCylinder S.H`. -/
theorem horizonCylinder_zero_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) ∞ (horizonZero S) := by
  rw [contMDiff_iff]
  refine ⟨continuous_const.prodMk continuous_id, fun x y => ?_⟩
  have htr : ContDiffOn ℝ ∞ ((chartAt Vec3 y.2) ∘ (chartAt Vec3 x).symm)
      ((chartAt Vec3 x).target ∩ (chartAt Vec3 x).symm ⁻¹' (chartAt Vec3 y.2).source) := by
    have hm := (contMDiff_iff.mp (contMDiff_id (I := 𝓘(ℝ, Vec3)) (M := S.H) (n := ∞))).2 x y.2
    simpa using hm
  have hcont : ContDiffOn ℝ ∞ (fun v : Vec3 =>
      ((0 : ℝ), (chartAt Vec3 y.2) ((chartAt Vec3 x).symm v)))
      ((extChartAt 𝓘(ℝ, Vec3) x).target ∩
        (extChartAt 𝓘(ℝ, Vec3) x).symm ⁻¹'
          (horizonZero S ⁻¹' (extChartAt 𝓘(ℝ, ℝ × Vec3) y).source)) := by
    refine contDiffOn_const.prodMk (htr.mono ?_)
    rintro v ⟨hv1, hv2⟩
    exact ⟨hv1.2, hv2.1.2⟩
  exact hcont

/-- Smooth projection `Prod.snd : HorizonCylinder S.H → S.H`. -/
theorem horizonCylinder_snd_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec3) ∞ (horizonSnd S) := by
  rw [contMDiff_iff]
  refine ⟨continuous_snd, fun x y => ?_⟩
  have htr : ContDiffOn ℝ ∞ ((chartAt Vec3 y) ∘ (chartAt Vec3 x.2).symm)
      ((chartAt Vec3 x.2).target ∩ (chartAt Vec3 x.2).symm ⁻¹' (chartAt Vec3 y).source) := by
    have hm := (contMDiff_iff.mp (contMDiff_id (I := 𝓘(ℝ, Vec3)) (M := S.H) (n := ∞))).2 x.2 y
    simpa using hm
  have hcomp : ContDiffOn ℝ ∞ (((chartAt Vec3 y) ∘ (chartAt Vec3 x.2).symm) ∘ Prod.snd)
      ((extChartAt 𝓘(ℝ, ℝ × Vec3) x).target ∩
        (extChartAt 𝓘(ℝ, ℝ × Vec3) x).symm ⁻¹'
          (horizonSnd S ⁻¹' (extChartAt 𝓘(ℝ, Vec3) y).source)) := by
    refine htr.comp contDiff_snd.contDiffOn ?_
    rintro ⟨ρ, v⟩ ⟨hv1, hv2⟩
    exact ⟨hv1.2.2, hv2.1⟩
  exact hcomp

theorem horizonEmb_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) ∞ S.horizonEmb := by
  have heq : S.horizonEmb = S.sliceCollar.map ∘ horizonZero S :=
    funext fun q => (S.sliceCollar_zero q).symm
  rw [heq]
  exact S.sliceCollar.embedded.contMDiff.comp (horizonCylinder_zero_contMDiff S)

theorem horizonEmb_isEmbedding (S : SmoothVacuumBlackHoleExterior) :
    Topology.IsEmbedding S.horizonEmb := by
  have heq : S.horizonEmb = S.sliceCollar.map ∘ horizonZero S :=
    funext fun q => (S.sliceCollar_zero q).symm
  rw [heq]
  have hι : Topology.IsEmbedding (horizonZero S) :=
    Topology.IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd
      Topology.IsEmbedding.id
  exact S.sliceCollar.embedded.isEmbedding.comp hι

theorem horizonEmb_inj (S : SmoothVacuumBlackHoleExterior) :
    Function.Injective S.horizonEmb :=
  (horizonEmb_isEmbedding S).injective

theorem gH_sliceFlat_pos (S : SmoothVacuumBlackHoleExterior) (q : S.H)
    (v : TangentSpace 𝓘(ℝ, Vec3) q) (hv : v ≠ 0) :
    0 < S.g.sliceFlat 𝓘(ℝ, Vec3) S.horizonEmb q v v := by
  have heq : S.horizonEmb = S.sliceCollar.map ∘ horizonZero S :=
    funext fun r => (S.sliceCollar_zero r).symm
  have hι_sm : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) ∞ (horizonZero S) :=
    horizonCylinder_zero_contMDiff S
  have hsnd_sm : ContMDiff 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec3) ∞ (horizonSnd S) :=
    horizonCylinder_snd_contMDiff S
  have hdv : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q v =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (horizonZero S q)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) (horizonZero S) q v) := by
    rw [heq, mfderiv_comp_apply q (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _)
      (hι_sm.mdifferentiable (by simp) _) v]
  have hne : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) (horizonZero S) q v ≠ 0 := by
    intro h0
    have hid : (horizonSnd S ∘ horizonZero S : S.H → S.H) = id := rfl
    have hv0 : v = 0 := by
      calc v = mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (horizonSnd S ∘ horizonZero S) q v := by
            rw [hid, mfderiv_id]; rfl
        _ = mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Vec3) (horizonSnd S) (horizonZero S q)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) (horizonZero S) q v) :=
            mfderiv_comp_apply q (hsnd_sm.mdifferentiable (by simp) (horizonZero S q))
              (hι_sm.mdifferentiable (by simp) q) v
        _ = 0 := by rw [h0, map_zero]
    exact hv hv0
  have hpos := S.sliceCollar.spacelike (horizonZero S q)
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ × Vec3) (horizonZero S) q v) hne
  change 0 < S.g.form (S.horizonEmb q)
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q v)
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q v)
  rw [hdv, ← S.sliceCollar_zero q]
  exact hpos

/-- Smooth induced Riemannian metric on the compact horizon cross-section `S.H`. -/
def gH (S : SmoothVacuumBlackHoleExterior) :
    PseudoRiemannianMetric 𝓘(ℝ, Vec3) S.H :=
  pullbackRiemannianMetric S S.horizonEmb (horizonEmb_contMDiff S)
    (gH_sliceFlat_pos S)

theorem gH_pos (S : SmoothVacuumBlackHoleExterior) (q : S.H)
    {v : TangentSpace 𝓘(ℝ, Vec3) q} (hv : v ≠ 0) :
    0 < (gH S).form q v v := by
  simpa only [gH, pullbackRiemannianMetric, LorentzianMetric.sliceFlat,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply] using
    gH_sliceFlat_pos S q v hv

/-! ## Section 5: Global Slice Diffeomorphism `ℝ × S.SliceInt ≃ₘ^∞ S.exterior` & `U(1)²` Actions -/

/-- The global flow map `(s, q) ↦ S.stationFlow s (S.sliceMarking.map q)` from `ℝ × S.SliceInt`
onto `S.exterior`. -/
def sliceFlow (S : SmoothVacuumBlackHoleExterior) (x : ℝ × S.SliceInt) : S.M :=
  S.stationFlow x.1 (S.sliceMarking.map x.2)

theorem sliceFlow_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) ∞ (sliceFlow S) :=
  S.station_smooth.comp (contMDiff_fst.prodMk
    (S.sliceMarking.embedded.contMDiff.comp contMDiff_snd))

theorem sliceFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (x : ℝ × S.SliceInt) :
    sliceFlow S x ∈ S.exterior := by
  have hmem : S.sliceMarking.map x.2 ∈ S.slice ∩ S.exterior :=
    S.sliceMarking_range ▸ Set.mem_range_self x.2
  exact stationFlow_mem_exterior S x.1 hmem.2

theorem sliceFlow_inj (S : SmoothVacuumBlackHoleExterior) :
    Function.Injective (sliceFlow S) := by
  rintro ⟨s₁, q₁⟩ ⟨s₂, q₂⟩ heq
  have hp : sliceFlow S (s₁, q₁) ∈ S.exterior := sliceFlow_mem_exterior S (s₁, q₁)
  have h1 : S.stationFlow (-s₁) (sliceFlow S (s₁, q₁)) ∈ S.slice := by
    have hmem : S.sliceMarking.map q₁ ∈ S.slice ∩ S.exterior :=
      S.sliceMarking_range ▸ Set.mem_range_self q₁
    simpa [sliceFlow, stationFlow_neg_cancel] using hmem.1
  have h2 : S.stationFlow (-s₂) (sliceFlow S (s₁, q₁)) ∈ S.slice := by
    have hmem : S.sliceMarking.map q₂ ∈ S.slice ∩ S.exterior :=
      S.sliceMarking_range ▸ Set.mem_range_self q₂
    rw [heq]
    simpa [sliceFlow, stationFlow_neg_cancel] using hmem.1
  obtain ⟨s₀, _, huniq⟩ := S.slice_meets_orbits _ hp
  have hs : s₁ = s₂ := neg_inj.mp ((huniq (-s₁) h1).trans (huniq (-s₂) h2).symm)
  subst hs
  have hq : S.sliceMarking.map q₁ = S.sliceMarking.map q₂ := by
    have := congrArg (S.stationFlow (-s₁)) heq
    simpa [sliceFlow, stationFlow_neg_cancel] using this
  exact Prod.ext rfl (S.sliceMarking.embedded.isEmbedding.injective hq)

theorem sliceFlow_surj_exterior (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.exterior) : ∃ x : ℝ × S.SliceInt, sliceFlow S x = p := by
  obtain ⟨s, hs, _⟩ := S.slice_meets_orbits p hp
  have hmem : S.stationFlow s p ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]
    exact ⟨hs, stationFlow_mem_exterior S s hp⟩
  obtain ⟨q, hq⟩ := hmem
  refine ⟨(-s, q), ?_⟩
  simp only [sliceFlow, hq, stationFlow_neg_cancel]

/-- Unique slice intersection time and projection on `S.exterior`. -/
def sliceFlowInv (S : SmoothVacuumBlackHoleExterior) (p : S.M) : ℝ × S.SliceInt :=
  if hp : p ∈ S.exterior then (sliceFlow_surj_exterior S hp).choose
  else (0, (sliceFlow_surj_exterior S (endRegion_subset_exterior S
    ⟨![0, S.R_end + 1, 0, 0, 0], by
      change S.R_end < spatialRadius ![0, S.R_end + 1, 0, 0, 0]
      unfold spatialRadius
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      have hpos : 0 < S.R_end + 1 := by linarith [S.R_end_pos]
      rw [show (S.R_end + 1) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = (S.R_end + 1) ^ 2 by ring,
        Real.sqrt_sq hpos.le]
      linarith, rfl⟩)).choose.2)

def sliceTime (S : SmoothVacuumBlackHoleExterior) (p : S.M) : ℝ :=
  (sliceFlowInv S p).1

def sliceProj (S : SmoothVacuumBlackHoleExterior) (p : S.M) : S.SliceInt :=
  (sliceFlowInv S p).2

theorem sliceFlow_sliceFlowInv (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.exterior) : sliceFlow S (sliceFlowInv S p) = p := by
  simp only [sliceFlowInv, dite_eq_left, hp]
  exact (sliceFlow_surj_exterior S hp).choose_spec

theorem sliceFlowInv_sliceFlow (S : SmoothVacuumBlackHoleExterior) (x : ℝ × S.SliceInt) :
    sliceFlowInv S (sliceFlow S x) = x :=
  sliceFlow_inj S (sliceFlow_sliceFlowInv S (sliceFlow_mem_exterior S x))

theorem sliceProj_sliceMarking (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    sliceProj S (S.sliceMarking.map q) = q := by
  have h : sliceFlow S (0, q) = S.sliceMarking.map q := by simp [sliceFlow, S.station_zero]
  have hi := sliceFlowInv_sliceFlow S (0, q)
  rw [h] at hi
  exact congrArg Prod.snd hi

theorem mfderiv_sliceFlow_bijective (S : SmoothVacuumBlackHoleExterior) (x : ℝ × S.SliceInt) :
    Function.Bijective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) (sliceFlow S) x) := by
  rcases x with ⟨s, q⟩
  -- Factor `sliceFlow = S.stationFlow s ∘ sliceFlow ∘ (fun (t, r) => (t - s, r))`
  let L := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) (sliceFlow S) (s, q)
  have hfin : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) (sliceFlow S (s, q))) := by
    change Module.finrank ℝ (ℝ × Coord4) = Module.finrank ℝ Coord5
    simp [Coord4, Coord5]
  suffices hinj : Function.Injective L from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  -- Compute `L (a, v)` by factoring out `S.stationFlow s`
  have hshift_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞
      (fun y : ℝ × S.SliceInt => (y.1 - s, y.2)) :=
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hL_eq : ∀ u : ℝ × TangentSpace 𝓘(ℝ, Coord4) q,
      L u = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.sliceMarking.map q)
        (u.1 • S.T (S.sliceMarking.map q) +
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q u.2) := by
    intro ⟨a, v⟩
    have h0 : sliceFlow S = S.stationFlow s ∘
        (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) := by
      funext ⟨t, r⟩; simp [sliceFlow, ← S.station_add]
    have hsub_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) ∞
        (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) :=
      (sliceFlow_smooth S).comp hshift_sm
    have hval : (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) (s, q) =
        S.sliceMarking.map q := by simp [S.station_zero]
    have hch1 : L (a, v) = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.sliceMarking.map q)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
          (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) (s, q) (a, v)) := by
      change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) (sliceFlow S) (s, q) (a, v) = _
      rw [h0, mfderiv_comp_apply (s, q)
        ((stationFlow_contMDiff S s).mdifferentiable (by simp) _)
        (hsub_sm.mdifferentiable (by simp) _)]
      have haux : ∀ {r : S.M}, r = S.sliceMarking.map q → ∀ w : Coord5,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) r w =
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.sliceMarking.map q) w := by
        rintro _ rfl _; rfl
      exact haux hval _
    rw [hch1]
    congr 1
    have hsplit : ((a, v) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) =
        ((a, (0 : TangentSpace 𝓘(ℝ, Coord4) q)) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) +
        (((0 : ℝ), v) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) := by
      ext <;> simp
    conv_lhs => rw [hsplit, map_add]
    congr 1
    · have hc1 : (fun t : ℝ => S.stationFlow (t - s) (S.sliceMarking.map q)) =
          (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) ∘
            (fun t : ℝ => (t, q)) := rfl
      have hpair1_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ (fun t : ℝ => (t, q)) :=
        contMDiff_id.prodMk contMDiff_const
      have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (fun t : ℝ => S.stationFlow (t - s) (S.sliceMarking.map q)) s (a : TangentSpace 𝓘(ℝ, ℝ) s) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
            (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2))
            (s, q) ((a, (0 : TangentSpace 𝓘(ℝ, Coord4) q)) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) := by
        let aT : TangentSpace 𝓘(ℝ, ℝ) s := a
        have hcm := mfderiv_comp_apply s (hsub_sm.mdifferentiable (by simp) _)
          (hpair1_sm.mdifferentiable (by simp) _) aT
        have hp := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord4))
          (x := s) (f := fun t : ℝ => t) (g := fun _ : ℝ => q)
          ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
          ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
        have hp' : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (fun t : ℝ => (t, q)) s aT =
            ((a, (0 : TangentSpace 𝓘(ℝ, Coord4) q)) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) := by
          rw [hp]
          change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) s aT,
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun _ : ℝ => q) s aT) = _
          rw [mfderiv_const]
          change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id s aT, (0 : TangentSpace 𝓘(ℝ, Coord4) q)) = _
          rw [mfderiv_id]; rfl
        rw [hc1]
        exact hcm.trans (congrArg _ hp')
      rw [← hd1]
      have hre : (fun t : ℝ => S.stationFlow (t - s) (S.sliceMarking.map q)) =
          (fun u : ℝ => S.stationFlow u (S.sliceMarking.map q)) ∘ (fun t : ℝ => t - s) := rfl
      have hsub_t : ContDiff ℝ ∞ (fun t : ℝ => t - s) := contDiff_id.sub contDiff_const
      have hcm2 := mfderiv_comp_apply (g := fun u : ℝ => S.stationFlow u (S.sliceMarking.map q))
        (f := fun t : ℝ => t - s) s
        ((stationFlow_orbit_contMDiff S (S.sliceMarking.map q)).mdifferentiable (by simp) (s - s))
        (hsub_t.contMDiff.mdifferentiable (by simp) s) (a : TangentSpace 𝓘(ℝ, ℝ) s)
      rw [hre]
      refine hcm2.trans ?_
      have hsub' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - s) s (a : TangentSpace 𝓘(ℝ, ℝ) s) = a := by
        have hfd : HasFDerivAt (fun t : ℝ => t - s) (ContinuousLinearMap.id ℝ ℝ) s :=
          (hasFDerivAt_id s).sub_const s
        rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
      rw [hsub', sub_self]
      calc mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u => S.stationFlow u (S.sliceMarking.map q)) (0 : ℝ) (a : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
          = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u => S.stationFlow u (S.sliceMarking.map q)) (0 : ℝ) (a • (1 : ℝ)) := by
              simp
        _ = a • S.T (S.sliceMarking.map q) := by rw [map_smul, ← S.T_gen]
    · have hc2 : S.sliceMarking.map =
          (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) ∘
            (fun r : S.SliceInt => (s, r)) := by
        funext r; simp [S.station_zero]
      have hpair2_sm : ContMDiff 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ (fun r : S.SliceInt => (s, r)) :=
        contMDiff_const.prodMk contMDiff_id
      have hd2 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5)
          ((fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2)) ∘
            (fun r : S.SliceInt => (s, r))) q v =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
            (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2))
            (s, q) (((0 : ℝ), v) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) := by
        rw [mfderiv_comp_apply q (hsub_sm.mdifferentiable (by simp) _)
          (hpair2_sm.mdifferentiable (by simp) _)]
        congr 1
        have hp := mfderiv_prodMk (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord4))
          (x := q) (f := fun _ : S.SliceInt => s) (g := fun r : S.SliceInt => r)
          ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
          ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
        rw [hp]
        change (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ) (fun _ : S.SliceInt => s) q v,
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (fun r : S.SliceInt => r) q v) = _
        rw [mfderiv_const]
        change ((0 : ℝ), mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) id q v) = _
        rw [mfderiv_id]; rfl
      have haux : ∀ (f : S.SliceInt → S.M) (hf : f = S.sliceMarking.map),
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) f q v =
            mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
              (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2))
              (s, q) (((0 : ℝ), v) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) →
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
            (fun y : ℝ × S.SliceInt => S.stationFlow (y.1 - s) (S.sliceMarking.map y.2))
            (s, q) (((0 : ℝ), v) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (s, q)) =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v := by
        rintro _ rfl h; exact h.symm
      exact haux _ hc2.symm hd2
  intro u₁ u₂ heq
  have hdiff : L (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
  rw [hL_eq (u₁ - u₂)] at hdiff
  have hst_inj : Function.Injective
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.sliceMarking.map q)) :=
    (S.g.toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
      S.g.toPseudoRiemannianMetric (S.stationFlow s) rfl
      (fun r u v => (S.station_isom s r u v).symm) _).injective
  have hzero : (u₁ - u₂).1 • S.T (S.sliceMarking.map q) +
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (u₁ - u₂).2 = 0 :=
    hst_inj (hdiff.trans (map_zero _).symm)
  have hpair := congrArg (fun w => S.g.form (S.sliceMarking.map q) (S.sliceMarking.normal q) w) hzero
  rw [map_add, map_smul, map_zero, S.sliceMarking.orth q (u₁ - u₂).2, add_zero, smul_eq_mul] at hpair
  have ha0 : (u₁ - u₂).1 = 0 := (mul_eq_zero.mp hpair).resolve_right (S.slice_T_transverse q)
  rw [ha0, zero_smul, zero_add] at hzero
  have hv0 : (u₁ - u₂).2 = 0 := by
    by_contra hvne
    have hpos := S.sliceMarking.spacelike q (u₁ - u₂).2 hvne
    change 0 < S.g.form (S.sliceMarking.map q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (u₁ - u₂).2)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q (u₁ - u₂).2) at hpos
    rw [hzero, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu0 : u₁ - u₂ = 0 := Prod.ext ha0 hv0
  exact sub_eq_zero.mp hu0

theorem sliceFlowInv_smoothOn (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ (sliceFlowInv S) S.exterior := by
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  let x₀ := sliceFlowInv S p
  have hx₀ : sliceFlow S x₀ = p := sliceFlow_sliceFlowInv S hp
  let cS := chartAt Coord4 x₀.2
  let cM := chartAt Coord5 p
  have hcS : cS ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord4) ∞ S.SliceInt :=
    IsManifold.chart_mem_maximalAtlas x₀.2
  have hcM : cM ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.chart_mem_maximalAtlas p
  have hx₀c : x₀.2 ∈ cS.source := mem_chart_source Coord4 x₀.2
  have hpc : p ∈ cM.source := mem_chart_source Coord5 p
  let y₀ : ℝ × Coord4 := (x₀.1, cS x₀.2)
  let z₀ : Coord5 := cM p
  let lift : ℝ × Coord4 → ℝ × S.SliceInt := fun y => (y.1, cS.symm y.2)
  have hlift_y0 : lift y₀ = x₀ := Prod.ext rfl (cS.left_inv hx₀c)
  let φ : ℝ × Coord4 → Coord5 := fun y => cM (sliceFlow S (lift y))
  have hφ_y0 : φ y₀ = z₀ := by simp [φ, z₀, hlift_y0, hx₀]
  have hcS_symm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (cS.symm : Coord4 → S.SliceInt) y₀.2 :=
    contMDiffAt_symm_of_mem_maximalAtlas hcS (cS.map_source hx₀c)
  have hlift_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ lift y₀ :=
    contMDiffAt_fst.prodMk (hcS_symm.comp y₀ contMDiffAt_snd)
  have hfl : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) ∞
      (fun y : ℝ × Coord4 => sliceFlow S (lift y)) y₀ :=
    ((sliceFlow_smooth S).contMDiffAt).comp y₀ hlift_sm
  have hcM' : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (cM : S.M → Coord5)
      (sliceFlow S (lift y₀)) := by
    rw [hlift_y0, hx₀]
    exact contMDiffAt_of_mem_maximalAtlas hcM hpc
  have hφ_prod : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) ∞ φ y₀ :=
    hcM'.comp y₀ hfl
  have hφ_sm : ContDiffAt ℝ ∞ φ y₀ := contDiffAt_of_contMDiffAt_prod hφ_prod
  -- `fderiv ℝ φ y₀` is a continuous linear equivalence
  have hφ_bij : Function.Bijective (fderiv ℝ φ y₀) := by
    have hlift_d := hlift_sm.mdifferentiableAt (by simp)
    have hfl_d := (sliceFlow_smooth S).mdifferentiable (by simp) (lift y₀)
    have hcM_d := hcM'.mdifferentiableAt (by simp)
    have heq : fderiv ℝ φ y₀ =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (cM : S.M → Coord5) (sliceFlow S (lift y₀))).comp
          ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) (sliceFlow S) (lift y₀)).comp
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift y₀)) := by
      rw [fderiv_eq_mfderiv_prod (hφ_prod.mdifferentiableAt (by simp))]
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord5))
        (I'' := 𝓘(ℝ, Coord5)) y₀ hcM_d (hfl_d.comp y₀ hlift_d)
      have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
        (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord5)) y₀ hfl_d hlift_d
      change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
        ((cM : S.M → Coord5) ∘ (sliceFlow S ∘ lift)) y₀ = _
      rw [h1, h2]
      rfl
    rw [heq]
    have hb1 : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (cM : S.M → Coord5)
        (sliceFlow S (lift y₀))) := by
      rw [hlift_y0, hx₀]
      have hinv := AtlasChart.deriv_invertible cM hcM hpc
      exact ⟨hinv.injective, hinv.surjective⟩
    have hb2 : Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5)
        (sliceFlow S) (lift y₀)) := mfderiv_sliceFlow_bijective S (lift y₀)
    have hb3 : Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
        lift y₀) := by
      let proj : ℝ × S.SliceInt → ℝ × Coord4 := fun x => (x.1, cS x.2)
      have hcS_at : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (cS : S.SliceInt → Coord4) (cS.symm y₀.2) := by
        rw [cS.left_inv hx₀c]
        exact contMDiffAt_of_mem_maximalAtlas hcS hx₀c
      have hproj_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
          proj (lift y₀) :=
        (contMDiffAt_fst.prodMk (hcS_at.comp (lift y₀) contMDiffAt_snd)).mdifferentiableAt (by simp)
      have hleft : proj ∘ lift =ᶠ[𝓝 y₀] id := by
        have hmem : ∀ᶠ y : ℝ × Coord4 in 𝓝 y₀, y.2 ∈ cS.target :=
          continuousAt_snd.eventually (cS.open_target.mem_nhds (cS.map_source hx₀c))
        filter_upwards [hmem] with y hy
        exact Prod.ext rfl (cS.right_inv hy)
      have hcomp_id := hleft.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
      rw [mfderiv_comp y₀ hproj_d hlift_d, mfderiv_id] at hcomp_id
      have hinj : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
          lift y₀) := fun a b hab => by
        have ha := congrArg (fun f => f a) hcomp_id
        have hb := congrArg (fun f => f b) hcomp_id
        simp only [ContinuousLinearMap.comp_apply] at ha hb
        have hcast := ha.symm.trans
          ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) proj (lift y₀)) hab).trans hb)
        exact (tangentSpaceCast (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (id y₀) ((proj ∘ lift) y₀)).injective hcast
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    exact hb1.comp (hb2.comp hb3)
  let L : (ℝ × Coord4) ≃L[ℝ] Coord5 :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap hφ_bij).toContinuousLinearEquiv
  have hfd : HasFDerivAt φ (L : (ℝ × Coord4) →L[ℝ] Coord5) y₀ :=
    (hφ_sm.differentiableAt (by simp)).hasFDerivAt
  let ψ : Coord5 → ℝ × Coord4 := hφ_sm.localInverse hfd (by simp)
  have hψ_sm : ContDiffAt ℝ ∞ ψ z₀ := by
    simpa only [hφ_y0] using hφ_sm.to_localInverse hfd (by simp)
  have hψ_z0 : ψ z₀ = y₀ := by
    simpa only [hφ_y0] using hφ_sm.localInverse_apply_image hfd (by simp)
  have hψ_right : ∀ᶠ z in 𝓝 z₀, φ (ψ z) = z := by
    dsimp only [ψ, ContDiffAt.localInverse]
    simpa only [hφ_y0] using (hφ_sm.hasStrictFDerivAt' hfd (by simp)).eventually_right_inverse
  -- Near `p`, `sliceFlowInv S q = lift (ψ (cM q))`
  have hlift_sm' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ lift (ψ (cM p)) :=
    hψ_z0.symm ▸ hlift_sm
  have hev : sliceFlowInv S =ᶠ[𝓝 p] fun q => lift (ψ (cM q)) := by
    have hcM_cont : ContinuousAt (cM : S.M → Coord5) p :=
      (contMDiffAt_of_mem_maximalAtlas hcM hpc).continuousAt
    have hψc_cont : ContinuousAt (fun q => ψ (cM q)) p := hψ_sm.continuousAt.comp hcM_cont
    have hψc_p : ψ (cM p) = y₀ := hψ_z0
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ cM.source := cM.open_source.mem_nhds hpc
    have h2 : ∀ᶠ q in 𝓝 p, φ (ψ (cM q)) = cM q := hcM_cont.eventually hψ_right
    have h3 : ∀ᶠ q in 𝓝 p, sliceFlow S (lift (ψ (cM q))) ∈ cM.source := by
      have hcont : ContinuousAt (fun q => sliceFlow S (lift (ψ (cM q)))) p :=
        (sliceFlow_smooth S).continuous.continuousAt.comp
          (ContinuousAt.comp (g := lift) (f := fun q => ψ (cM q)) hlift_sm'.continuousAt hψc_cont)
      exact hcont.eventually (cM.open_source.mem_nhds (by
        change sliceFlow S (lift (ψ (cM p))) ∈ cM.source
        rw [hψc_p, hlift_y0, hx₀]; exact hpc))
    filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    have heq : sliceFlow S (lift (ψ (cM q))) = q := cM.injOn hq3 hq1 hq2
    conv_lhs => rw [← heq]
    exact sliceFlowInv_sliceFlow S _
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hcM_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (cM : S.M → Coord5) p :=
    contMDiffAt_of_mem_maximalAtlas hcM hpc
  have hψ1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun z => (ψ z).1) z₀ :=
    contMDiffAt_iff_contDiffAt.mpr (contDiff_fst.contDiffAt.comp z₀ hψ_sm)
  have hψ2 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (fun z => (ψ z).2) z₀ :=
    contMDiffAt_iff_contDiffAt.mpr (contDiff_snd.contDiffAt.comp z₀ hψ_sm)
  have hψc : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ (fun q => ψ (cM q)) p :=
    (hψ1.comp p hcM_at).prodMk (hψ2.comp p hcM_at)
  exact hlift_sm'.comp p hψc

theorem sliceTime_smoothOn (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (sliceTime S) S.exterior :=
  contMDiff_fst.comp_contMDiffOn (sliceFlowInv_smoothOn S)

theorem sliceProj_smoothOn (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (sliceProj S) S.exterior :=
  contMDiff_snd.comp_contMDiffOn (sliceFlowInv_smoothOn S)

theorem sliceInt_t2 (S : SmoothVacuumBlackHoleExterior) : T2Space S.SliceInt :=
  S.sliceMarking.embedded.isEmbedding.t2Space

theorem sliceInt_secondCountable (S : SmoothVacuumBlackHoleExterior) :
    SecondCountableTopology S.SliceInt :=
  S.sliceMarking.embedded.isEmbedding.secondCountableTopology

theorem sliceInt_simplyConnected (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace S.SliceInt := by
  have : SimplyConnectedSpace S.exterior := S.exterior_simplyConnected
  let ι : C(S.SliceInt, S.exterior) :=
    ⟨fun q => ⟨S.sliceMarking.map q, (S.sliceMarking_range ▸ Set.mem_range_self q).2⟩,
     Continuous.subtype_mk S.sliceMarking.embedded.contMDiff.continuous
       (fun q => (S.sliceMarking_range ▸ Set.mem_range_self q).2)⟩
  let proj : C(S.exterior, S.SliceInt) :=
    ⟨fun p => sliceProj S p.1,
     continuousOn_iff_continuous_domRestrict.mp (sliceProj_smoothOn S).continuousOn⟩
  have htime_cont : Continuous (fun p : S.exterior => sliceTime S p.1) :=
    continuousOn_iff_continuous_domRestrict.mp (sliceTime_smoothOn S).continuousOn
  let heq : ContinuousMap.HomotopyEquiv S.SliceInt S.exterior :=
    { toFun := ι
      invFun := proj
      left_inv := by
        have h : proj.comp ι = ContinuousMap.id S.SliceInt := by
          ext q; exact sliceProj_sliceMarking S q
        rw [h]
      right_inv := ⟨{
        toFun := fun tp =>
          ⟨S.stationFlow ((tp.1 : ℝ) * sliceTime S tp.2.1) (S.sliceMarking.map (sliceProj S tp.2.1)),
           stationFlow_mem_exterior S _
             (S.sliceMarking_range ▸ Set.mem_range_self (sliceProj S tp.2.1)).2⟩
        continuous_toFun := Continuous.subtype_mk
          (S.station_smooth.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).mul
              (htime_cont.comp continuous_snd)).prodMk
              (S.sliceMarking.embedded.contMDiff.continuous.comp
                (proj.continuous.comp continuous_snd)))) _
        map_zero_left := fun p => Subtype.ext (by simp [ι, proj, S.station_zero])
        map_one_left := fun p => Subtype.ext (by
          simpa [sliceFlow, sliceTime, sliceProj] using sliceFlow_sliceFlowInv S p.2) }⟩ }
  exact heq.simplyConnectedSpace

theorem sliceInt_connected (S : SmoothVacuumBlackHoleExterior) : ConnectedSpace S.SliceInt := by
  have := sliceInt_simplyConnected S
  infer_instance

/-- Induced smooth isometric `U(1)²`-action on `S.SliceInt`. -/
def axialSlice (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) : S.SliceInt :=
  sliceProj S (S.axialFlow θ₁ θ₂ (S.sliceMarking.map q))

theorem sliceMarking_axialSlice (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    S.sliceMarking.map (axialSlice S θ₁ θ₂ q) = S.axialFlow θ₁ θ₂ (S.sliceMarking.map q) := by
  have hmem : S.sliceMarking.map q ∈ S.slice ∩ S.exterior :=
    S.sliceMarking_range ▸ Set.mem_range_self q
  have hmem' : S.axialFlow θ₁ θ₂ (S.sliceMarking.map q) ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]
    exact ⟨S.slice_axial θ₁ θ₂ _ hmem.1, axialFlow_mem_exterior S θ₁ θ₂ hmem.2⟩
  obtain ⟨q', hq'⟩ := hmem'
  have hproj : axialSlice S θ₁ θ₂ q = q' := by
    unfold axialSlice
    rw [← hq', sliceProj_sliceMarking]
  rw [hproj, hq']

theorem axialSlice_zero (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    axialSlice S 0 0 q = q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, S.axial_zero]

theorem axialSlice_add (S : SmoothVacuumBlackHoleExterior) (a₁ a₂ b₁ b₂ : ℝ) (q : S.SliceInt) :
    axialSlice S (a₁ + b₁) (a₂ + b₂) q = axialSlice S a₁ a₂ (axialSlice S b₁ b₂ q) := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, sliceMarking_axialSlice, sliceMarking_axialSlice, S.axial_add]

theorem axialSlice_period₁ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    axialSlice S (θ₁ + 2 * Real.pi) θ₂ q = axialSlice S θ₁ θ₂ q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, sliceMarking_axialSlice, S.axial_period₁]

theorem axialSlice_period₂ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    axialSlice S θ₁ (θ₂ + 2 * Real.pi) q = axialSlice S θ₁ θ₂ q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, sliceMarking_axialSlice, S.axial_period₂]

theorem axialSlice_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord4) ∞
      (fun x : (ℝ × ℝ) × S.SliceInt => axialSlice S x.1.1 x.1.2 x.2) := by
  intro x
  refine contMDiffAt_of_comp_smoothEmbedding (f := S.sliceMarking.map) S.sliceMarking.embedded ?_
  have hcomp : S.sliceMarking.map ∘ (fun y : (ℝ × ℝ) × S.SliceInt => axialSlice S y.1.1 y.1.2 y.2) =
      fun y : (ℝ × ℝ) × S.SliceInt => S.axialFlow y.1.1 y.1.2 (S.sliceMarking.map y.2) :=
    funext fun y => sliceMarking_axialSlice S y.1.1 y.1.2 y.2
  rw [hcomp]
  have hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) ∞
      (fun y : (ℝ × ℝ) × S.SliceInt => S.axialFlow y.1.1 y.1.2 (S.sliceMarking.map y.2)) :=
    S.axial_smooth.comp (contMDiff_fst.prodMk (S.sliceMarking.embedded.contMDiff.comp contMDiff_snd))
  exact hsm.contMDiffAt

theorem axialSlice_isom (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt)
    (u v : TangentSpace 𝓘(ℝ, Coord4) q) :
    (gSlice S).form (axialSlice S θ₁ θ₂ q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q u)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q v) =
    (gSlice S).form q u v := by
  have hsm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
    (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hchain : ∀ w : TangentSpace 𝓘(ℝ, Coord4) q,
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (axialSlice S θ₁ θ₂ q)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceMarking.map q)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q w) := by
    intro w
    have hcomp : S.sliceMarking.map ∘ axialSlice S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map :=
      funext (sliceMarking_axialSlice S θ₁ θ₂)
    have h1 := mfderiv_comp_apply q (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) w
    have h2 := mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) w
    have h3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) q w =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map) q w := by
      rw [hcomp]
    rw [← h1, h3, h2]
  simp only [gSlice, pullbackRiemannianMetric, ContinuousLinearMap.bilinearComp_apply]
  rw [hchain u, hchain v, sliceMarking_axialSlice, S.axial_isom]

/-- Induced smooth isometric `U(1)²`-action on the compact horizon cross-section `S.H`. -/
def axialH (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) : S.H :=
  (axialFlow_mem_horizonEmb_range S θ₁ θ₂ q).choose

theorem horizonEmb_axialH (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    S.horizonEmb (axialH S θ₁ θ₂ q) = S.axialFlow θ₁ θ₂ (S.horizonEmb q) :=
  (axialFlow_mem_horizonEmb_range S θ₁ θ₂ q).choose_spec

theorem axialH_zero (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    axialH S 0 0 q = q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, S.axial_zero]

theorem axialH_add (S : SmoothVacuumBlackHoleExterior) (a₁ a₂ b₁ b₂ : ℝ) (q : S.H) :
    axialH S (a₁ + b₁) (a₂ + b₂) q = axialH S a₁ a₂ (axialH S b₁ b₂ q) := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, horizonEmb_axialH, horizonEmb_axialH, S.axial_add]

theorem axialH_period₁ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    axialH S (θ₁ + 2 * Real.pi) θ₂ q = axialH S θ₁ θ₂ q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, horizonEmb_axialH, S.axial_period₁]

theorem axialH_period₂ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    axialH S θ₁ (θ₂ + 2 * Real.pi) q = axialH S θ₁ θ₂ q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, horizonEmb_axialH, S.axial_period₂]

theorem axialH_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3) ∞
      (fun x : (ℝ × ℝ) × S.H => axialH S x.1.1 x.1.2 x.2) := by
  let g : (ℝ × ℝ) × S.H → HorizonCylinder S.H := fun x => (((0 : ℝ), axialH S x.1.1 x.1.2 x.2) : HorizonCylinder S.H)
  have hg_sm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) ∞ g := by
    intro x
    refine contMDiffAt_of_comp_smoothEmbedding (f := S.sliceCollar.map) S.sliceCollar.embedded ?_
    have hcomp : S.sliceCollar.map ∘ g =
        fun y : (ℝ × ℝ) × S.H => S.axialFlow y.1.1 y.1.2 (S.horizonEmb y.2) :=
      funext fun y => by
        change S.sliceCollar.map (((0 : ℝ), axialH S y.1.1 y.1.2 y.2) : HorizonCylinder S.H) = _
        rw [S.sliceCollar_zero, horizonEmb_axialH]
    rw [hcomp]
    exact (S.axial_smooth.comp
      (contMDiff_fst.prodMk ((horizonEmb_contMDiff S).comp contMDiff_snd))).contMDiffAt
  exact (horizonCylinder_snd_contMDiff S).comp hg_sm

theorem axialH_isom (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H)
    (u v : TangentSpace 𝓘(ℝ, Vec3) q) :
    (gH S).form (axialH S θ₁ θ₂ q)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q u)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q v) =
    (gH S).form q u v := by
  have hsm : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (axialH S θ₁ θ₂) :=
    (axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hchain : ∀ w : TangentSpace 𝓘(ℝ, Vec3) q,
      mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (axialH S θ₁ θ₂ q)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb q)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) := by
    intro w
    have hcomp : S.horizonEmb ∘ axialH S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.horizonEmb :=
      funext (horizonEmb_axialH S θ₁ θ₂)
    have h1 := mfderiv_comp_apply q ((horizonEmb_contMDiff S).mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) w
    have h2 := mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      ((horizonEmb_contMDiff S).mdifferentiable (by simp) _) w
    have h3 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ axialH S θ₁ θ₂) q w =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.horizonEmb) q w := by
      rw [hcomp]
    rw [← h1, h3, h2]
  simp only [gH, pullbackRiemannianMetric, ContinuousLinearMap.bilinearComp_apply]
  rw [hchain u, hchain v, horizonEmb_axialH, S.axial_isom]

/-! ## Section 6: Isometry Rigidity, Effectiveness, Horizon Non-Fixation & Axis Corners -/

theorem axialFlow_isLocalIsometry (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) :
    S.g.IsLocalIsometry S.g (axialFlowHomeo S θ₁ θ₂).toOpenPartialHomeomorph :=
  ⟨(axialFlow_contMDiff S θ₁ θ₂).contMDiffOn,
   (axialFlow_contMDiff S (-θ₁) (-θ₂)).contMDiffOn,
   fun p _ u v => S.axial_isom θ₁ θ₂ p u v⟩

theorem id_isLocalIsometry (S : SmoothVacuumBlackHoleExterior) :
    S.g.IsLocalIsometry S.g (OpenPartialHomeomorph.refl S.M) :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun p _ u v => by
    change S.g.form p (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id p v) = S.g.form p u v
    simp [mfderiv_id]⟩

private theorem exists_int_of_cos_one_sin_zero {θ : ℝ}
    (hc : Real.cos θ = 1) (hs : Real.sin θ = 0) :
    ∃ m : ℤ, θ = 2 * Real.pi * m := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hck : Real.cos (k * Real.pi) = 1 := by rwa [hk]
  rw [Real.cos_int_mul_pi] at hck
  have heven : Even k := by
    by_contra hodd
    have h1 := (Int.not_even_iff_odd.mp hodd).neg_one_zpow (α := ℝ)
    linarith
  obtain ⟨m, rfl⟩ := heven
  refine ⟨m, ?_⟩
  rw [← hk]
  push_cast
  ring

/-- A `2π`-periodic rotation fixing the asymptotic end chart must have angles in `2πℤ`. -/
theorem period_of_axialFlow_eq_id_endRegion (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} (hid : EqOn (S.axialFlow θ₁ θ₂) id S.endRegion) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  let R := S.R_end + 1
  have hRpos : 0 < R := by linarith [S.R_end_pos]
  let x : Coord5 := ![0, R, 0, R, 0]
  have hx : x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x
    unfold spatialRadius
    simp only [x, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : R ^ 2 + 0 ^ 2 + R ^ 2 + 0 ^ 2 = 2 * R ^ 2 := by ring
    rw [hsq]
    have hle : R ≤ Real.sqrt (2 * R ^ 2) := by
      have hsq_le : R ^ 2 ≤ 2 * R ^ 2 := by nlinarith [sq_nonneg R]
      calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hRpos.le).symm
        _ ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt hsq_le
    linarith
  have hmem : S.endChart x ∈ S.endRegion := ⟨x, hx, rfl⟩
  have hfix : S.axialFlow θ₁ θ₂ (S.endChart x) = S.endChart x := hid hmem
  rw [← S.endChart_axial θ₁ θ₂ x hx] at hfix
  have hrot_mem : axialRot5 θ₁ θ₂ x ∈ endDomain S.R_end := by
    simpa [endDomain, spatialRadius_axialRot5] using hx
  have hrot_eq : axialRot5 θ₁ θ₂ x = x := by
    have := congrArg S.endChartInv hfix
    rwa [S.endChart_left_inv _ hrot_mem, S.endChart_left_inv _ hx] at this
  have hc1 : Real.cos θ₁ = 1 := by
    have h := congrFun hrot_eq 1
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at h
    exact mul_right_cancel₀ hRpos.ne' (h.trans (one_mul R).symm)
  have hs1 : Real.sin θ₁ = 0 := by
    have h := congrFun hrot_eq 2
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hRpos.ne'
  have hc2 : Real.cos θ₂ = 1 := by
    have h := congrFun hrot_eq 3
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at h
    exact mul_right_cancel₀ hRpos.ne' (h.trans (one_mul R).symm)
  have hs2 : Real.sin θ₂ = 0 := by
    have h := congrFun hrot_eq 4
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hRpos.ne'
  obtain ⟨m, hm⟩ := exists_int_of_cos_one_sin_zero hc1 hs1
  obtain ⟨n, hn⟩ := exists_int_of_cos_one_sin_zero hc2 hs2
  exact ⟨m, n, hm, hn⟩

/-- If `S.axialFlow θ₁ θ₂` fixes one exterior point `p ∈ S.exterior` together with its entire
tangent space `T_p M`, then `(θ₁, θ₂) ∈ (2πℤ)²`. -/
theorem axialFlow_fix_tangent_exterior_imp_period (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {p : S.M} (hp : p ∈ S.exterior)
    (hfix : S.axialFlow θ₁ θ₂ p = p)
    (hd : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p)) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  have : SimplyConnectedSpace S.exterior := S.exterior_simplyConnected
  have hpre : IsPreconnected S.exterior :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have heq : EqOn (S.axialFlow θ₁ θ₂) id S.exterior := by
    have h := MGHD.localIsometry_agrees_on_preconnected
      (axialFlow_isLocalIsometry S θ₁ θ₂) (id_isLocalIsometry S)
      (isOpen_exterior S) hpre (subset_univ _) (subset_univ _) hp hfix
      (by
        have hid_d : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
            ((OpenPartialHomeomorph.refl S.M : OpenPartialHomeomorph S.M S.M) : S.M → S.M) p =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := mfderiv_id
        rw [hid_d]
        apply eq_of_heq
        have h1 : HEq (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p)
            (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p)) := by
          rw [hd]; exact heq_of_eq_rec _ _
        exact h1.trans (HEq.symm (by
          exact heq_of_eq_rec _ _)))
    exact h
  exact period_of_axialFlow_eq_id_endRegion S (heq.mono (endRegion_subset_exterior S))

/-- Helper: a Lorentzian isometry fixing a spacelike hyperplane pointwise and preserving `timeOrient`
must also fix its unit timelike normal (hence equal the identity on the full tangent space). -/
private theorem isometry_fix_normal_of_fix_hyperplane (S : SmoothVacuumBlackHoleExterior)
    {f : S.M → S.M} {p : S.M}
    (hIsom : ∀ u v : TangentSpace 𝓘(ℝ, Coord5) p,
      S.g.form p (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p u)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) = S.g.form p u v)
    (hFut : S.g.form p (S.timeOrient.field p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (S.timeOrient.field p)) < 0)
    (n : TangentSpace 𝓘(ℝ, Coord5) p) (hn_unit : S.g.form p n n = -1)
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    (ι : EX →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p)
    (hdim : Module.finrank ℝ EX + 1 = Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) p))
    (hι_inj : Function.Injective ι)
    (hι_orth : ∀ v : EX, S.g.form p n (ι v) = 0)
    (hfix_ι : ∀ v : EX, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (ι v) = ι v) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
  let L := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p
  -- Every tangent vector decomposes as `c • n + ι v`
  have hdecomp : ∀ w : TangentSpace 𝓘(ℝ, Coord5) p,
      ∃ (c : ℝ) (v : EX), w = c • n + ι v := by
    intro w
    -- First show `LinearMap.range ι` has codimension 1 and does not contain `n`
    let U : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := LinearMap.range ι.toLinearMap
    let V : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := Submodule.span ℝ {n}
    have hdisj : Disjoint V U := by
      rw [Submodule.disjoint_def]
      intro x hxV hxU
      rw [Submodule.mem_span_singleton] at hxV
      rcases hxV with ⟨a, rfl⟩
      rcases hxU with ⟨v, hv⟩
      have h0 : S.g.form p n (a • n) = 0 := by rw [← hv]; exact hι_orth v
      rw [map_smul, smul_eq_mul, hn_unit] at h0
      have ha : a = 0 := by linarith
      simp [ha]
    have hdimU : Module.finrank ℝ U = Module.finrank ℝ EX :=
      LinearMap.finrank_range_of_inj hι_inj
    have hn_ne : n ≠ 0 := fun h => by rw [h, map_zero] at hn_unit; norm_num at hn_unit
    have hdimV : Module.finrank ℝ V = 1 := finrank_span_singleton hn_ne
    have hsup : V ⊔ U = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V U
      rw [hdisj.eq_bot, finrank_bot, add_zero, hdimV, hdimU] at h1
      linarith
    have hw : w ∈ V ⊔ U := hsup.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨x, hxV, y, hyU, rfl⟩
    rw [Submodule.mem_span_singleton] at hxV
    rcases hxV with ⟨c, rfl⟩
    rcases hyU with ⟨v, rfl⟩
    exact ⟨c, v, rfl⟩
  -- `L n` is orthogonal to `range ι`, so `L n = a • n` with `a² = 1`
  obtain ⟨a, v₀, hLn⟩ := hdecomp (L n)
  have hv0_orth : ∀ v : EX, S.g.form p (ι v₀) (ι v) = 0 := by
    intro v
    have h1 : S.g.form p (L n) (ι v) = 0 := by
      rw [← hfix_ι v, hIsom, hι_orth v]
    rw [hLn, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hι_orth v, mul_zero, zero_add] at h1
    exact h1
  have hv0_zero : ι v₀ = 0 := by
    by_contra hne
    have hpos : 0 < S.g.form p (ι v₀) (ι v₀) :=
      ObserverFrame.positive_perpendicular S.g (by linarith : S.g.form p n n < 0) hne (hι_orth v₀)
    linarith [hv0_orth v₀]
  rw [hv0_zero, add_zero] at hLn
  have ha_sq : a ^ 2 = 1 := by
    have h1 : S.g.form p (L n) (L n) = -1 := by rw [hIsom, hn_unit]
    rw [hLn, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      hn_unit] at h1
    nlinarith
  -- Rule out `a = -1` using `hFut`
  have ha_eq : a = 1 := by
    rcases sq_eq_one_iff.mp ha_sq with h1 | hm1
    · exact h1
    · exfalso
      obtain ⟨c_t, v_t, ht⟩ := hdecomp (S.timeOrient.field p)
      have ht_tl : S.g.form p (S.timeOrient.field p) (S.timeOrient.field p) < 0 :=
        S.timeOrient.timelike p
      have hL_t : L (S.timeOrient.field p) = (-c_t) • n + ι v_t := by
        rw [ht, map_add, map_smul, hLn, hm1, hfix_ι]; simp
      have hg_tt : S.g.form p (S.timeOrient.field p) (S.timeOrient.field p) =
          -(c_t ^ 2) + S.g.form p (ι v_t) (ι v_t) := by
        rw [ht]
        simp only [map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul, hn_unit, hι_orth, S.g.symmetric p (ι v_t) n]
        ring
      have hg_tLt : S.g.form p (S.timeOrient.field p) (L (S.timeOrient.field p)) =
          c_t ^ 2 + S.g.form p (ι v_t) (ι v_t) := by
        rw [hL_t, ht]
        simp only [map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul, hn_unit, hι_orth, S.g.symmetric p (ι v_t) n]
        ring
      have hsp_nonneg : 0 ≤ S.g.form p (ι v_t) (ι v_t) := by
        by_cases hv : ι v_t = 0
        · simp [hv]
        · exact (ObserverFrame.positive_perpendicular S.g (by linarith : S.g.form p n n < 0)
            hv (hι_orth v_t)).le
      nlinarith [sq_nonneg c_t]
  rw [ha_eq, one_smul] at hLn
  ext w
  obtain ⟨c, v, rfl⟩ := hdecomp w
  change L (c • n + ι v) = c • n + ι v
  rw [map_add, map_smul, hLn, hfix_ι]

/-- Faithfulness of the linear isotropy representation on `S.SliceInt`:
if `axialSlice S θ₁ θ₂` fixes a point `q : S.SliceInt` and its tangent space `T_q SliceInt`,
then `(θ₁, θ₂) ∈ (2πℤ)²`. -/
theorem axialSlice_fix_tangent_imp_period (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {q : S.SliceInt}
    (hfix : axialSlice S θ₁ θ₂ q = q)
    (hd : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q)) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  let p := S.sliceMarking.map q
  have hp_ext : p ∈ S.exterior := (S.sliceMarking_range ▸ Set.mem_range_self q).2
  have hfixM : S.axialFlow θ₁ θ₂ p = p := by
    rw [← sliceMarking_axialSlice, hfix]
  have hsm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
    (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hfix_ι : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v) =
      hfixM ▸ mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v := by
    intro v
    have hcomp : S.sliceMarking.map ∘ axialSlice S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map :=
      funext (sliceMarking_axialSlice S θ₁ θ₂)
    have h1 := mfderiv_comp_apply q (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) v
    have h2 := mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) v
    have h3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) q v =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map) q v := by
      rw [hcomp]
    rw [h1, h2] at h3
    have haux : ∀ {q' : S.SliceInt} {p' : S.M} (hq' : q' = q) (hp' : p' = p)
        (D : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q')
        (u : TangentSpace 𝓘(ℝ, Coord5) p'),
        HEq D (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q)) →
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q' (D v) = u →
        HEq u (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v) := by
      rintro _ _ rfl rfl D u hD hu
      have hD' := eq_of_heq hD
      subst hD'
      exact heq_of_eq hu.symm
    have hhd : HEq (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q)) := by
      rw [hd]; exact heq_of_eq_rec _ _
    apply eq_of_heq
    exact (haux hfix hfixM _ _ hhd h3).trans
      (HEq.symm (by exact heq_of_eq_rec _ _))
  -- Apply `isometry_fix_normal_of_fix_hyperplane` after rewriting `hfixM`
  have hL_id : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p =
      hfixM ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
    have haux : ∀ {p' : S.M} (heq : p' = p)
        (f : S.M → S.M) (hfp : f p = p')
        (hIsom : ∀ u v, S.g.form p' (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p u)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) = S.g.form p u v)
        (hFut : S.g.form p' (S.timeOrient.field p')
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (S.timeOrient.field p)) < 0)
        (hfix_ι' : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v) =
          heq ▸ mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p =
          heq ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
      rintro _ rfl f _ hIsom' hFut' hfix_ι''
      refine isometry_fix_normal_of_fix_hyperplane S hIsom' hFut'
        (S.sliceMarking.normal q) (S.sliceMarking.unit q)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q)
        (by change Module.finrank ℝ Coord4 + 1 = Module.finrank ℝ Coord5; simp [Coord4, Coord5])
        (S.sliceMarking.embedded.isImmersion.mfderiv_injective (by simp) q)
        (S.sliceMarking.orth q) hfix_ι''
    exact haux hfixM (S.axialFlow θ₁ θ₂) rfl (S.axial_isom θ₁ θ₂ p)
      (axialFlow_preserves_timeOrient S θ₁ θ₂ p) hfix_ι
  exact axialFlow_fix_tangent_exterior_imp_period S hp_ext hfixM hL_id

/-- Faithfulness of the linear isotropy representation on the compact horizon `S.H`:
if `axialH S θ₁ θ₂` fixes a point `q : S.H` and its tangent space `T_q H`, then
`(θ₁, θ₂) ∈ (2πℤ)²`. -/
theorem axialH_fix_tangent_imp_period (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {q : S.H}
    (hfix : axialH S θ₁ θ₂ q = q)
    (hd : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q)) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  let x₀ : HorizonCylinder S.H := ((0 : ℝ), q)
  let p := S.horizonEmb q
  have hp_col : S.sliceCollar.map x₀ = p := S.sliceCollar_zero q
  have hfixM : S.axialFlow θ₁ θ₂ p = p := by
    rw [← horizonEmb_axialH, hfix]
  -- `S.axialFlow θ₁ θ₂` preserves `sliceCollar.map` with `id` on `ℝ` and `axialH θ₁ θ₂` on `S.H`
  let φH : HorizonCylinder S.H → HorizonCylinder S.H := fun x => (x.1, axialH S θ₁ θ₂ x.2)
  have hsmH : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (axialH S θ₁ θ₂) :=
    (axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hφH_sm : ContMDiff 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞ φH := by
    rw [contMDiff_iff]
    refine ⟨continuous_fst.prodMk (hsmH.continuous.comp continuous_snd), fun x y => ?_⟩
    have hm := (contMDiff_iff.mp hsmH).2 x.2 y.2
    have hcomp : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 =>
        (z.1, (chartAt Vec3 y.2) (axialH S θ₁ θ₂ ((chartAt Vec3 x.2).symm z.2))))
        ((extChartAt 𝓘(ℝ, ℝ × Vec3) x).target ∩
          (extChartAt 𝓘(ℝ, ℝ × Vec3) x).symm ⁻¹' (φH ⁻¹' (extChartAt 𝓘(ℝ, ℝ × Vec3) y).source)) := by
      refine contDiff_fst.contDiffOn.prodMk (hm.comp contDiff_snd.contDiffOn ?_)
      rintro ⟨ρ, v⟩ ⟨hv1, hv2⟩
      exact ⟨⟨Set.mem_univ v, hv1.2.2⟩, ⟨hv2.1.2, Set.mem_univ _⟩⟩
    exact hcomp
  have hcol_comm : S.sliceCollar.map ∘ φH = S.axialFlow θ₁ θ₂ ∘ S.sliceCollar.map := by
    funext ⟨ρ, r⟩
    exact (S.sliceCollar_axial θ₁ θ₂ ρ r (axialH S θ₁ θ₂ r) (horizonEmb_axialH S θ₁ θ₂ r).symm).symm
  have hfix_col : φH x₀ = x₀ := Prod.ext rfl hfix
  -- Compute `mfderiv φH x₀` directly in the chart `(refl ℝ).prod (chartAt Vec3 q)`
  have hφH_d : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) φH x₀ =
      hfix_col ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀) := by
    let cH := chartAt Vec3 q
    have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q
    have hqc : q ∈ cH.source := mem_chart_source Vec3 q
    let cP : OpenPartialHomeomorph (HorizonCylinder S.H) (ℝ × Vec3) :=
      chartAt (ℝ × Vec3) x₀
    have hcP_mem : cP ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × Vec3) ∞ (HorizonCylinder S.H) :=
      IsManifold.chart_mem_maximalAtlas x₀
    have hx0c : x₀ ∈ cP.source := mem_chart_source (ℝ × Vec3) x₀
    have haux_id : ∀ {x' : HorizonCylinder S.H} (hx' : x' = x₀)
        (T : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × Vec3) x'),
        (∀ w, mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x' (T w) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x₀ w) →
        T = hx' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀) := by
      rintro _ rfl T hT
      apply ContinuousLinearMap.ext; intro w
      exact (AtlasChart.deriv_invertible cP hcP_mem hx0c).injective (hT w)
    refine haux_id hfix_col _ fun w => ?_
    have hcomp_cP : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) (φH x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) φH x₀ w) =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ((cP : HorizonCylinder S.H → ℝ × Vec3) ∘ φH) x₀ w :=
      (mfderiv_comp_apply x₀
        ((contMDiffAt_of_mem_maximalAtlas hcP_mem (hfix_col.symm ▸ hx0c)).mdifferentiableAt (by simp))
        (hφH_sm.mdifferentiable (by simp) x₀) w).symm
    rw [hcomp_cP]
    let gH : Vec3 → Vec3 := fun v => cH (axialH S θ₁ θ₂ (cH.symm v))
    let gP : ℝ × Vec3 → ℝ × Vec3 := fun z => (z.1, gH z.2)
    have hgH_sm : ContDiffAt ℝ ∞ gH (cH q) := by
      have hcH_s : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH.symm : Vec3 → S.H) (cH q) :=
        contMDiffAt_symm_of_mem_maximalAtlas hcH (cH.map_source hqc)
      have hcH_f : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH : S.H → Vec3)
          (axialH S θ₁ θ₂ (cH.symm (cH q))) := by
        rw [cH.left_inv hqc, hfix]
        exact contMDiffAt_of_mem_maximalAtlas hcH hqc
      exact contMDiffAt_iff_contDiffAt.mp (hcH_f.comp (cH q) (hsmH.contMDiffAt.comp (cH q) hcH_s))
    have hgH_d : fderiv ℝ gH (cH q) = ContinuousLinearMap.id ℝ Vec3 := by
      have hcH_s : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH.symm : Vec3 → S.H) (cH q) :=
        contMDiffAt_symm_of_mem_maximalAtlas hcH (cH.map_source hqc)
      have hcH_f : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH : S.H → Vec3)
          (axialH S θ₁ θ₂ (cH.symm (cH q))) := by
        rw [cH.left_inv hqc, hfix]
        exact contMDiffAt_of_mem_maximalAtlas hcH hqc
      apply ContinuousLinearMap.ext; intro v
      have h1 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) gH (cH q) v =
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) (axialH S θ₁ θ₂ (cH.symm (cH q)))
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) (cH.symm (cH q))
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH.symm : Vec3 → S.H) (cH q) v)) := by
        change mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ((cH : S.H → Vec3) ∘ (axialH S θ₁ θ₂ ∘ cH.symm)) (cH q) v = _
        have hm1 := mfderiv_comp_apply (cH q) (hcH_f.mdifferentiableAt (by simp))
          ((hsmH.mdifferentiable (by simp) _).comp (cH q) (hcH_s.mdifferentiableAt (by simp))) v
        have hm2 := mfderiv_comp_apply (cH q) (hsmH.mdifferentiable (by simp) _)
          (hcH_s.mdifferentiableAt (by simp)) v
        rw [hm1, hm2]
        rfl
      have h2 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) gH (cH q) v = v := by
        rw [h1]
        have hleft : (cH : S.H → Vec3) ∘ (cH.symm : Vec3 → S.H) =ᶠ[𝓝 (cH q)] id :=
          Filter.mem_of_superset (cH.open_target.mem_nhds (cH.map_source hqc)) fun y hy => cH.right_inv hy
        have hqeq : cH.symm (cH q) = q := cH.left_inv hqc
        have hcid : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q
            (hqeq ▸ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH.symm : Vec3 → S.H) (cH q) v) = v := by
          have hcm := congrArg (fun T => T v) (hleft.mfderiv_eq (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)))
          rw [mfderiv_comp_apply (cH q)
            ((contMDiffAt_of_mem_maximalAtlas hcH (by rw [cH.left_inv hqc]; exact hqc)).mdifferentiableAt (by simp))
            (hcH_s.mdifferentiableAt (by simp)), mfderiv_id] at hcm
          have haux : ∀ {r : S.H} (hr : r = q) (u : TangentSpace 𝓘(ℝ, Vec3) r),
              mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) r u =
              mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q (hr ▸ u) := by
            rintro _ rfl u; rfl
          rw [haux hqeq] at hcm
          have hcast : ∀ {a b : Vec3} (hab : a = b) (x : Vec3),
              (tangentSpaceCast 𝓘(ℝ, Vec3) a b) x = x := by
            rintro _ _ rfl x; rfl
          exact hcm.trans (hcast (cH.right_inv (cH.map_source hqc)).symm v)
        have haux2 : ∀ {r₁ r₂ : S.H} (h1' : r₁ = q) (h2' : r₂ = q)
            (u : TangentSpace 𝓘(ℝ, Vec3) r₁)
            (L : TangentSpace 𝓘(ℝ, Vec3) r₁ →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) r₂),
            (h1' ▸ L : TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) r₂) =
              h2' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) →
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) r₂ (L u) =
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q (h1' ▸ u) := by
          rintro _ _ rfl rfl u _ rfl; rfl
        have hfix' : axialH S θ₁ θ₂ (cH.symm (cH q)) = q := by rw [hqeq, hfix]
        have hL' : (hqeq ▸ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) (cH.symm (cH q)) :
            TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂ (cH.symm (cH q)))) =
            hfix' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
          have haux3 : ∀ {r : S.H} (hr : r = q) (hf' : axialH S θ₁ θ₂ r = q),
              (hr ▸ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) r :
                TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂ r)) =
              hf' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
            rintro _ rfl _; exact hd
          exact haux3 hqeq hfix'
        rw [haux2 hqeq hfix' _ _ hL']
        exact hcid
      rw [mfderiv_eq_fderiv] at h2
      exact h2
    have hgP_d : HasFDerivAt gP (ContinuousLinearMap.id ℝ (ℝ × Vec3)) (cP x₀) := by
      have h1 : HasFDerivAt (fun z : ℝ × Vec3 => z.1) (ContinuousLinearMap.fst ℝ ℝ Vec3) (cP x₀) :=
        (ContinuousLinearMap.fst ℝ ℝ Vec3).hasFDerivAt
      have h2 : HasFDerivAt (fun z : ℝ × Vec3 => gH z.2)
          ((ContinuousLinearMap.id ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) (cP x₀) := by
        have hfd : HasFDerivAt gH (ContinuousLinearMap.id ℝ Vec3) (cH q) := by
          rw [← hgH_d]; exact (hgH_sm.differentiableAt (by simp)).hasFDerivAt
        exact hfd.comp (cP x₀) (ContinuousLinearMap.snd ℝ ℝ Vec3).hasFDerivAt
      have hp := h1.prodMk h2
      convert hp using 1
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl
    have hev_cP : (cP : HorizonCylinder S.H → ℝ × Vec3) ∘ φH =ᶠ[𝓝 x₀]
        gP ∘ (cP : HorizonCylinder S.H → ℝ × Vec3) := by
      filter_upwards [cP.open_source.mem_nhds hx0c] with x hx
      have hx2 : x.2 ∈ cH.source := hx.2
      change (x.1, cH (axialH S θ₁ θ₂ x.2)) = (x.1, cH (axialH S θ₁ θ₂ (cH.symm (cH x.2))))
      rw [cH.left_inv hx2]
    have hmeq := congrArg (fun T => T w) (hev_cP.mfderiv_eq (I := 𝓘(ℝ, ℝ × Vec3)) (I' := 𝓘(ℝ, ℝ × Vec3)))
    change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ((cP : HorizonCylinder S.H → ℝ × Vec3) ∘ φH) x₀ w : ℝ × Vec3) =
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x₀ w : ℝ × Vec3)
    rw [hmeq]
    have hcast : ∀ {a b : ℝ × Vec3} (hab : a = b) (u : TangentSpace 𝓘(ℝ, ℝ × Vec3) a),
        ((tangentSpaceCast 𝓘(ℝ, ℝ × Vec3) a b) u : ℝ × Vec3) = (u : ℝ × Vec3) := by
      rintro _ _ rfl u; rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hcast hev_cP.self_of_nhds.symm]
    have hcm := mfderiv_comp_apply x₀ hgP_d.differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hcP_mem hx0c).mdifferentiableAt (by simp)) w
    rw [hcm]
    change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) gP (cP x₀)
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x₀ w) : ℝ × Vec3) = _
    rw [mfderiv_eq_fderiv, hgP_d.fderiv]
    rfl
  -- Hence `mfderiv (S.axialFlow θ₁ θ₂) p` fixes the full 4D tangent space of `sliceCollar`
  have hfixM_col : S.axialFlow θ₁ θ₂ (S.sliceCollar.map x₀) = S.sliceCollar.map x₀ := by
    rw [hp_col]; exact hfixM
  have hfix_ι : ∀ v : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceCollar.map x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) =
      hfixM_col ▸ mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v := by
    intro v
    have h1 := mfderiv_comp_apply x₀
      (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _)
      (hφH_sm.mdifferentiable (by simp) _) v
    have h2 := mfderiv_comp_apply x₀
      ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _) v
    have h3 : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ φH) x₀ v =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceCollar.map) x₀ v := by
      rw [hcol_comm]
    rw [h1, h2] at h3
    have haux : ∀ {x' : HorizonCylinder S.H} {p' : S.M} (hx' : x' = x₀) (hp' : p' = S.sliceCollar.map x₀)
        (D : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × Vec3) x')
        (u : TangentSpace 𝓘(ℝ, Coord5) p'),
        HEq D (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀)) →
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x' (D v) = u →
        HEq u (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) := by
      rintro _ _ rfl rfl D u hD hu
      have hD' := eq_of_heq hD
      subst hD'
      exact heq_of_eq hu.symm
    have hhd : HEq (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) φH x₀)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀)) := by
      rw [hφH_d]; exact heq_of_eq_rec _ _
    apply eq_of_heq
    exact (haux hfix_col hfixM_col _ _ hhd h3).trans
      (HEq.symm (by exact heq_of_eq_rec _ _))
  -- Deduce `mfderiv (S.axialFlow θ₁ θ₂) p = id` on `T_p M`
  have hL_id : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceCollar.map x₀) =
      hfixM_col ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀)) := by
    have haux : ∀ {p' : S.M} (heq : p' = S.sliceCollar.map x₀)
        (f : S.M → S.M)
        (hIsom : ∀ u v, S.g.form p' (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀) u)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀) v) =
          S.g.form (S.sliceCollar.map x₀) u v)
        (hFut : S.g.form p' (S.timeOrient.field p')
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀)
            (S.timeOrient.field (S.sliceCollar.map x₀))) < 0)
        (hfix_ι' : ∀ v : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀)
            (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) =
          heq ▸ mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀) =
          heq ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀)) := by
      rintro _ rfl f hIsom' hFut' hfix_ι''
      refine isometry_fix_normal_of_fix_hyperplane S hIsom' hFut'
        (S.sliceCollar.normal x₀) (S.sliceCollar.unit x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀)
        (by change Module.finrank ℝ (ℝ × Vec3) + 1 = Module.finrank ℝ Coord5; simp [Vec3, Coord5])
        (S.sliceCollar.embedded.isImmersion.mfderiv_injective (by simp) x₀)
        (S.sliceCollar.orth x₀) hfix_ι''
    exact haux hfixM_col (S.axialFlow θ₁ θ₂) (S.axial_isom θ₁ θ₂ _)
      (axialFlow_preserves_timeOrient S θ₁ θ₂ _) hfix_ι
  -- By local isometry rigidity, `S.axialFlow θ₁ θ₂ = id` on an open neighborhood `W` of `p`
  have hgerm : S.axialFlow θ₁ θ₂ =ᶠ[𝓝 (S.sliceCollar.map x₀)] id :=
    MGHD.localIsometry_agrees_of_first_jet
      (axialFlow_isLocalIsometry S θ₁ θ₂) (id_isLocalIsometry S)
      (mem_univ _) (mem_univ _) hfixM_col
      (by
        have hid_d : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
            ((OpenPartialHomeomorph.refl S.M : OpenPartialHomeomorph S.M S.M) : S.M → S.M)
            (S.sliceCollar.map x₀) =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀)) := mfderiv_id
        rw [hid_d]
        apply eq_of_heq
        have h1 : HEq (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceCollar.map x₀))
            (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀))) := by
          rw [hL_id]; exact heq_of_eq_rec _ _
        exact h1.trans (HEq.symm (by
          exact heq_of_eq_rec _ _)))
  -- Pick small `ρ > 0` with `S.sliceCollar.map (ρ, q) ∈ W ∩ S.exterior`
  obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.mp hgerm
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp (hWo.preimage
    (S.sliceCollar.embedded.contMDiff.continuous.comp
      (show Continuous (fun ρ : ℝ => ((ρ, q) : HorizonCylinder S.H)) from
        continuous_id.prodMk continuous_const))) 0 hpW
  let ρ := δ / 2
  have hρpos : 0 < ρ := half_pos hδpos
  have hρ_mem : S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H) ∈ W := hδsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρpos]; dsimp only [ρ]; linarith)
  have hρ_ext : S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H) ∈ S.exterior :=
    S.sliceCollar_pos_mem_exterior ρ q hρpos
  have hgerm_ρ : S.axialFlow θ₁ θ₂ =ᶠ[𝓝 (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H))] id :=
    Filter.mem_of_superset (hWo.mem_nhds hρ_mem) hWsub
  have hfix_ρ : S.axialFlow θ₁ θ₂ (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H)) =
      S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H) :=
    hgerm_ρ.self_of_nhds
  have hd_ρ : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂)
        (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H)) =
      hfix_ρ ▸ ContinuousLinearMap.id ℝ
        (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H))) := by
    have h1 := hgerm_ρ.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5))
    have haux : ∀ {p₁ p₂ : S.M} (heq : p₁ = p₂)
        (L₁ : TangentSpace 𝓘(ℝ, Coord5) p₂ →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p₁),
        L₁ = (tangentSpaceCast 𝓘(ℝ, Coord5) p₂ p₁).toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p₂)) →
        L₁ = heq ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p₂) := by
      rintro _ _ rfl _ h
      rw [h]
      apply ContinuousLinearMap.ext
      intro v
      rfl
    exact haux hfix_ρ _ (by simpa [mfderiv_id] using h1)
  exact axialFlow_fix_tangent_exterior_imp_period S hρ_ext hfix_ρ hd_ρ

/-- If a smooth 1-parameter flow has vanishing generator at `p` and commutes with itself, it
fixes `p` for all parameter values. -/
theorem flow_fix_of_generator_zero (S : SmoothVacuumBlackHoleExterior)
    (Ψ : ℝ → S.M → S.M)
    (hSm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ x.1 x.2))
    (hZero : ∀ p, Ψ 0 p = p)
    (hAdd : ∀ a b p, Ψ (a + b) p = Ψ a (Ψ b p))
    {p : S.M} (h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Ψ s p) 0 (1 : ℝ) = 0) :
    ∀ t : ℝ, Ψ t p = p := by
  let A : Set ℝ := {t : ℝ | Ψ t p = p}
  have hcont : Continuous (fun t : ℝ => Ψ t p) :=
    hSm.continuous.comp (continuous_id.prodMk continuous_const)
  have hA_closed : IsClosed A := isClosed_eq hcont continuous_const
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    let c := chartAt Coord5 p
    have hpc : p ∈ c.source := mem_chart_source Coord5 p
    have hmem : ∀ᶠ t in 𝓝 t₀, Ψ t p ∈ c.source :=
      hcont.continuousAt.eventually (c.open_source.mem_nhds (by
        change Ψ t₀ p ∈ c.source; rw [ht₀]; exact hpc))
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.eventually_nhds_iff.mp hmem
    -- On `Metric.ball t₀ ε`, the coordinate curve `t ↦ c (Ψ t p)` has derivative `0` everywhere
    have hderiv_zero : ∀ t ∈ Metric.ball t₀ ε, deriv (fun s => c (Ψ s p)) t = 0 := by
      intro t ht
      have ht_src : Ψ t p ∈ c.source := hεsub ht
      have hcomp : (fun s => c (Ψ s p)) =
          (c : S.M → Coord5) ∘ (Ψ t) ∘ (fun u => Ψ u p) ∘ (fun s => s - t) := by
        funext s; simp only [Function.comp_apply, ← hAdd, add_sub_cancel]
      have hd_sub : HasFDerivAt (fun s : ℝ => s - t) (ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).sub_const t
      have hd_orb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u => Ψ u p) (t - t) :=
        (hSm.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
      have hd_Ψt : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) (Ψ (t - t) p) :=
        (hSm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
      have hd_c : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c : S.M → Coord5) (Ψ t (Ψ (t - t) p)) := by
        rw [sub_self, hZero]
        exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p) ht_src).mdifferentiableAt (by simp)
      have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => c (Ψ s p)) t (1 : ℝ) = 0 := by
        have hc1 := mfderiv_comp_apply (g := (c : S.M → Coord5) ∘ Ψ t ∘ fun u => Ψ u p)
          (f := fun s : ℝ => s - t) t
          (hd_c.comp (t - t) (hd_Ψt.comp (t - t) hd_orb))
          hd_sub.differentiableAt.mdifferentiableAt (1 : ℝ)
        have hc2 := mfderiv_comp_apply (g := (c : S.M → Coord5) ∘ Ψ t) (f := fun u => Ψ u p)
          (t - t) (hd_c.comp (Ψ (t - t) p) hd_Ψt) hd_orb
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ))
        have hc3 := mfderiv_comp_apply (g := (c : S.M → Coord5)) (f := Ψ t) (Ψ (t - t) p) hd_c hd_Ψt
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u => Ψ u p) (t - t)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ)))
        have hs1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ) = (1 : ℝ) := by
          rw [mfderiv_eq_fderiv, hd_sub.fderiv]; rfl
        rw [hcomp]
        refine hc1.trans (hc2.trans (hc3.trans ?_))
        rw [hs1, sub_self, h0, map_zero, map_zero]
      have hd_all : DifferentiableAt ℝ (fun s => c (Ψ s p)) t := by
        have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun s => c (Ψ s p)) t :=
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p) ht_src).comp t
            ((hSm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt)
        exact (contMDiffAt_iff_contDiffAt.mp hcm).differentiableAt (by simp)
      rw [hd_all.hasFDerivAt.hasDerivAt.deriv]
      rw [mfderiv_eq_fderiv] at hm
      exact hm
    obtain ⟨a₀, ha₀⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball t₀ ε).isPreconnected
      (fun s hs => by
        have hs_src : Ψ s p ∈ c.source := hεsub hs
        have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun u => c (Ψ u p)) s :=
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p) hs_src).comp s
            ((hSm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt)
        exact ((contMDiffAt_iff_contDiffAt.mp hm).differentiableAt (by simp)).differentiableWithinAt)
      hderiv_zero
    have hconst : ∀ t ∈ Metric.ball t₀ ε, c (Ψ t p) = c (Ψ t₀ p) := fun t ht =>
      (ha₀ t ht).trans (ha₀ t₀ (Metric.mem_ball_self hεpos)).symm
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hεpos) fun t ht => ?_
    have hc_eq : c (Ψ t p) = c p := (hconst t ht).trans (by rw [ht₀])
    exact c.injOn (hεsub ht) hpc hc_eq
  have h0_mem : (0 : ℝ) ∈ A := hZero p
  have hAu : A = Set.univ :=
    isClopen_iff.mp ⟨hA_closed, hA_open⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem⟩)
  intro t
  have htA : t ∈ A := hAu.symm ▸ Set.mem_univ t
  exact htA

theorem axialFlow_fix_of_Φ_zero (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (h1 : S.Φ₁ p = 0) (h2 : S.Φ₂ p = 0) (θ₁ θ₂ : ℝ) :
    S.axialFlow θ₁ θ₂ p = p := by
  have hf1 : ∀ t : ℝ, S.axialFlow t 0 p = p :=
    flow_fix_of_generator_zero S (fun θ q => S.axialFlow θ 0 q)
      (S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
      S.axial_zero (fun a b q => by simpa using S.axial_add a 0 b 0 q)
      (by rwa [← S.Φ₁_gen])
  have hf2 : ∀ t : ℝ, S.axialFlow 0 t p = p :=
    flow_fix_of_generator_zero S (fun θ q => S.axialFlow 0 θ q)
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
      S.axial_zero (fun a b q => by simpa using S.axial_add 0 a 0 b q)
      (by rwa [← S.Φ₂_gen])
  calc S.axialFlow θ₁ θ₂ p = S.axialFlow (θ₁ + 0) (0 + θ₂) p := by simp
    _ = S.axialFlow θ₁ 0 (S.axialFlow 0 θ₂ p) := S.axial_add θ₁ 0 0 θ₂ p
    _ = p := by rw [hf2 θ₂, hf1 θ₁]

/-- Construct an orthonormal basis for any finite-dimensional real vector space equipped with
a symmetric positive-definite bilinear form. -/
theorem exists_orthonormalBasis_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (hPos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun u v => B u v
      conj_inner_symm := fun u v => by simp [hSymm u v]
      re_inner_nonneg := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        · exact (hPos v hv).le
      definite := fun v hv => by
        by_contra hne
        exact (hPos v hne).ne' hv
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let ob := stdOrthonormalBasis ℝ V
  refine ⟨ob.toBasis, fun i j => ?_⟩
  have h := orthonormal_iff_ite.mp ob.orthonormal i j
  exact h

/-- Continuous `O(3)`-valued representation of `ℝ × ℝ` sending `(0, 0) ↦ 1` lands in `SO(3)`. -/
private theorem isSO3_of_continuous_orth_rep (ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hcont : Continuous ρ)
    (horth : ∀ x, (ρ x)ᵀ * ρ x = 1)
    (h0 : ρ (0, 0) = 1) :
    ∀ x, OrbitSpace.IsSO3 (ρ x) := by
  intro x
  refine ⟨horth x, ?_⟩
  have hdet_sq : ∀ y, (ρ y).det ^ 2 = 1 := fun y => by
    have h1 := congrArg Matrix.det (horth y)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  have hdet_cont : Continuous (fun y => (ρ y).det) :=
    (continuous_id.matrix_det).comp hcont
  let S1 : Set (ℝ × ℝ) := {y | (ρ y).det = 1}
  let Sm1 : Set (ℝ × ℝ) := {y | (ρ y).det = -1}
  have hcl1 : IsClosed S1 := isClosed_eq hdet_cont continuous_const
  have hclm1 : IsClosed Sm1 := isClosed_eq hdet_cont continuous_const
  have hunion : S1 ∪ Sm1 = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S1, Sm1]
    exact sq_eq_one_iff.mp (hdet_sq y)
  have hdisj : Disjoint S1 Sm1 := Set.disjoint_left.mpr fun y h1 hm1 => by
    change (ρ y).det = 1 at h1
    change (ρ y).det = -1 at hm1
    linarith
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ S1 := by simp [S1, h0]
  have hopen1 : IsOpen S1 := by
    have : S1 = Sm1ᶜ := by
      ext y; constructor
      · intro h1 hm1; exact Set.disjoint_left.mp hdisj h1 hm1
      · intro hnm1
        rcases sq_eq_one_iff.mp (hdet_sq y) with h1 | hm1
        · exact h1
        · exact absurd hm1 hnm1
    rw [this]; exact hclm1.isOpen_compl
  have hS1_univ : S1 = Set.univ :=
    isClopen_iff.mp ⟨hcl1, hopen1⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(0, 0), h0_mem⟩)
  have hxS1 : x ∈ S1 := hS1_univ.symm ▸ Set.mem_univ x
  exact hxS1

/-- Linear isotropy operator `d(act (2π x.1) (2π x.2))_{q₀}` at a fixed point `q₀` of a smooth
`U(1)²`-action on a manifold `B`. -/
private noncomputable def torusIsotropyCLM
    (EB : Type*) {B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀) (x : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀ :=
  (hfix (2 * Real.pi * x.1) (2 * Real.pi * x.2)).symm ▸
    mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀

private theorem torusIsotropyCLM_isom
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    (gB : PseudoRiemannianMetric 𝓘(ℝ, EB) B)
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hIsom : ∀ θ₁ θ₂ u v, gB.form (act θ₁ θ₂ q₀)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act θ₁ θ₂) q₀ u)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act θ₁ θ₂) q₀ v) = gB.form q₀ u v)
    (x : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, EB) q₀) :
    gB.form q₀ (torusIsotropyCLM EB act q₀ hfix x u) (torusIsotropyCLM EB act q₀ hfix x v) =
      gB.form q₀ u v := by
  have haux : ∀ {r : B} (hr : r = q₀)
      (f : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) r),
      gB.form r (f u) (f v) = gB.form q₀ u v →
      gB.form q₀ ((hr.symm ▸ f : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀) u)
        ((hr.symm ▸ f : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀) v) =
        gB.form q₀ u v := by
    rintro _ rfl _ h; exact h
  exact haux (hfix _ _) _ (hIsom _ _ u v)

private theorem torusIsotropyCLM_zero
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hZero : ∀ r, act 0 0 r = r) :
    torusIsotropyCLM EB act q₀ hfix (0, 0) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) := by
  apply ContinuousLinearMap.ext; intro v
  change @Eq EB (torusIsotropyCLM EB act q₀ hfix (0, 0) v) v
  rw [torusIsotropyCLM, transport_clm_apply (hfix _ _)]
  have hfun : act (2 * Real.pi * 0) (2 * Real.pi * 0) = id := by
    simp only [mul_zero]; exact funext hZero
  have hmf : ∀ {f : B → B}, f = id → @Eq EB (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) f q₀ v) v := by
    rintro _ rfl; rw [mfderiv_id]; rfl
  exact hmf hfun

private theorem torusIsotropyCLM_add
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hAdd : ∀ a₁ a₂ b₁ b₂ r, act (a₁ + b₁) (a₂ + b₂) r = act a₁ a₂ (act b₁ b₂ r))
    (hDiff : ∀ θ₁ θ₂, MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act θ₁ θ₂) q₀)
    (x y : ℝ × ℝ) :
    torusIsotropyCLM EB act q₀ hfix (x + y) =
      (torusIsotropyCLM EB act q₀ hfix x).comp (torusIsotropyCLM EB act q₀ hfix y) := by
  apply ContinuousLinearMap.ext; intro v
  change @Eq EB (torusIsotropyCLM EB act q₀ hfix (x + y) v)
    (torusIsotropyCLM EB act q₀ hfix x (torusIsotropyCLM EB act q₀ hfix y v))
  rw [torusIsotropyCLM, transport_clm_apply (hfix _ _),
    torusIsotropyCLM, transport_clm_apply (hfix _ _)]
  have hcomp : act (2 * Real.pi * (x + y).1) (2 * Real.pi * (x + y).2) =
      act (2 * Real.pi * x.1) (2 * Real.pi * x.2) ∘
      act (2 * Real.pi * y.1) (2 * Real.pi * y.2) := by
    funext r; simp only [Prod.fst_add, Prod.snd_add, Function.comp_apply, mul_add, hAdd]
  have hfy : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB)
      (act (2 * Real.pi * x.1) (2 * Real.pi * x.2))
      (act (2 * Real.pi * y.1) (2 * Real.pi * y.2) q₀) := by
    rw [hfix]; exact hDiff _ _
  have hmf : ∀ {f : B → B},
      f = act (2 * Real.pi * x.1) (2 * Real.pi * x.2) ∘ act (2 * Real.pi * y.1) (2 * Real.pi * y.2) →
      @Eq EB (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) f q₀ v)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀
          (torusIsotropyCLM EB act q₀ hfix y v)) := by
    rintro _ rfl
    rw [mfderiv_comp_apply q₀ hfy (hDiff _ _) v]
    exact mfderiv_apply_coe_eq_of_point_eq (act (2 * Real.pi * x.1) (2 * Real.pi * x.2))
      (hfix _ _) _ _ (transport_clm_apply (hfix _ _) _ v).symm
  exact hmf hcomp

private theorem torusIsotropyCLM_per
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hPer₁ : ∀ θ₁ θ₂ r, act (θ₁ + 2 * Real.pi) θ₂ r = act θ₁ θ₂ r)
    (hPer₂ : ∀ θ₁ θ₂ r, act θ₁ (θ₂ + 2 * Real.pi) r = act θ₁ θ₂ r)
    (x : ℝ × ℝ) (m n : ℤ) :
    torusIsotropyCLM EB act q₀ hfix (x.1 + m, x.2 + n) = torusIsotropyCLM EB act q₀ hfix x := by
  have hp1 : ∀ (k : ℤ) (a b : ℝ) (r : B), act (a + 2 * Real.pi * k) b r = act a b r := by
    intro k a b r
    induction k with
    | zero => simp
    | succ k ih =>
      have h : a + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) = (a + 2 * Real.pi * ((k : ℤ) : ℝ)) + 2 * Real.pi := by
        push_cast; ring
      rw [h, hPer₁, ih]
    | pred k ih =>
      have h : a + 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
          a + 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [← hPer₁, h, ih]
  have hp2 : ∀ (k : ℤ) (a b : ℝ) (r : B), act a (b + 2 * Real.pi * k) r = act a b r := by
    intro k a b r
    induction k with
    | zero => simp
    | succ k ih =>
      have h : b + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) = (b + 2 * Real.pi * ((k : ℤ) : ℝ)) + 2 * Real.pi := by
        push_cast; ring
      rw [h, hPer₂, ih]
    | pred k ih =>
      have h : b + 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
          b + 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [← hPer₂, h, ih]
  have hfun : act (2 * Real.pi * (x.1 + m)) (2 * Real.pi * (x.2 + n)) =
      act (2 * Real.pi * x.1) (2 * Real.pi * x.2) := by
    funext r; rw [mul_add, mul_add, hp1, hp2]
  apply ContinuousLinearMap.ext; intro v
  change @Eq EB (torusIsotropyCLM EB act q₀ hfix (x.1 + m, x.2 + n) v)
    (torusIsotropyCLM EB act q₀ hfix x v)
  rw [torusIsotropyCLM, transport_clm_apply (hfix _ _),
    torusIsotropyCLM, transport_clm_apply (hfix _ _)]
  have hmf : ∀ {f : B → B}, f = act (2 * Real.pi * x.1) (2 * Real.pi * x.2) →
      @Eq EB (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) f q₀ v)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀ v) := by
    rintro _ rfl; rfl
  exact hmf hfun

private theorem torusIsotropyCLM_continuous
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    (act : ℝ → ℝ → B → B)
    (hSmooth : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) ∞
      (fun z : (ℝ × ℝ) × B => act z.1.1 z.1.2 z.2))
    (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (v : TangentSpace 𝓘(ℝ, EB) q₀) :
    Continuous (fun x : ℝ × ℝ => torusIsotropyCLM EB act q₀ hfix x v) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let F : (ℝ × ℝ) × B → B := fun z => act (2 * Real.pi * z.1.1) (2 * Real.pi * z.1.2) z.2
  have hF_sm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) ∞ F :=
    hSmooth.comp
      ((((contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_snd.comp contMDiff_fst))).prodMk
        contMDiff_snd)
  let trB := trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀
  let trP := trivializationAt ((ℝ × ℝ) × EB)
    (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB))) (x₀, q₀)
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ((ℝ × ℝ) × EB) →L[ℝ] EB) ∞
      (fun x => inTangentCoordinates ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB)
        (fun y : ℝ × ℝ => (y, q₀)) (fun y : ℝ × ℝ => F (y, q₀))
        (fun y => mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (y, q₀)) x₀ x) x₀ :=
    ((hF_sm.contMDiffAt (x := (x₀, q₀))).mfderiv_const (m := ∞) (by simp)).comp x₀
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
  let v0 : (ℝ × ℝ) × EB := (((0 : ℝ), (0 : ℝ)), (v : EB))
  have htr_cont : ContinuousAt (fun x : ℝ × ℝ =>
      (trB.continuousLinearEquivAt ℝ q₀
        (mem_baseSet_trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀)).symm
        ((inTangentCoordinates ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB)
          (fun y : ℝ × ℝ => (y, q₀)) (fun y : ℝ × ℝ => F (y, q₀))
          (fun y => mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (y, q₀)) x₀ x) v0)) x₀ :=
    (trB.continuousLinearEquivAt ℝ q₀ _).symm.continuous.continuousAt.comp
      (hcoord.continuousAt.clm_apply continuousAt_const)
  refine htr_cont.congr (Filter.Eventually.of_forall fun x => ?_)
  have hmemP : (x, q₀) ∈ trP.baseSet := by
    change (x, q₀) ∈ ((chartAt ℝ x₀.1).source ×ˢ (chartAt ℝ x₀.2).source) ×ˢ (chartAt EB q₀).source
    exact ⟨⟨mem_univ _, mem_univ _⟩, mem_chart_source EB q₀⟩
  have hFxq : F (x, q₀) = q₀ := hfix _ _
  have hFx0 : F (x₀, q₀) = q₀ := hfix _ _
  have hmemB' : F (x, q₀) ∈ (trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) (F (x₀, q₀))).baseSet := by
    rw [hFxq, hFx0]; exact mem_baseSet_trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀
  change (trB.continuousLinearEquivAt ℝ q₀ _).symm
    ((ContinuousLinearMap.inCoordinates ((ℝ × ℝ) × EB)
      (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB))) EB (TangentSpace 𝓘(ℝ, EB))
      (x₀, q₀) (x, q₀) (F (x₀, q₀)) (F (x, q₀))
      (mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (x, q₀))) v0) =
    torusIsotropyCLM EB act q₀ hfix x v
  rw [ContinuousLinearMap.inCoordinates_eq hmemP hmemB']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsymmP : ((trivializationAt ((ℝ × ℝ) × EB)
      (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB))) (x₀, q₀)).continuousLinearEquivAt ℝ
      (x, q₀) hmemP).symm v0 = (((0 : ℝ), (0 : ℝ)), v) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (trivializationAt_prod_same_second (IX := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (by ext ⟨a, b⟩; simp [ModelWithCorners.prod])
      (fun _ _ => ⟨rfl, rfl⟩) x₀ x q₀ (0, 0) v).symm
  rw [hsymmP]
  have htan : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (x, q₀) (((0 : ℝ), (0 : ℝ)), v) =
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀ v := by
    have hcomp : act (2 * Real.pi * x.1) (2 * Real.pi * x.2) = F ∘ (fun r : B => (x, r)) := rfl
    have hpair_sm : ContMDiff 𝓘(ℝ, EB) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) ∞
        (fun r : B => (x, r)) := contMDiff_const.prodMk contMDiff_id
    rw [hcomp, mfderiv_comp_apply q₀ (hF_sm.mdifferentiable (by simp) _)
      (hpair_sm.mdifferentiable (by simp) _)]
    congr 1
    have hp := mfderiv_prodMk (I := 𝓘(ℝ, EB)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, EB))
      (x := q₀) (f := fun _ : B => x) (g := fun r : B => r)
      ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
    rw [hp]
    change (((0 : ℝ), (0 : ℝ)), v) =
      (mfderiv 𝓘(ℝ, EB) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun _ : B => x) q₀ v,
       mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (fun r : B => r) q₀ v)
    rw [mfderiv_const]
    change (((0 : ℝ), (0 : ℝ)), v) = (((0 : ℝ), (0 : ℝ)), mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) id q₀ v)
    rw [mfderiv_id]; rfl
  rw [htan]
  have haux : ∀ {r r₀ : B} (hr : r = q₀) (hr0 : r₀ = q₀)
      (hrmem : r ∈ (trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) r₀).baseSet)
      (u : TangentSpace 𝓘(ℝ, EB) r),
      @Eq EB ((trB.continuousLinearEquivAt ℝ q₀ (mem_baseSet_trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀)).symm
        (((trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) r₀).continuousLinearEquivAt ℝ r hrmem) u)) u := by
    intro r r₀ hr hr0 hrmem u
    subst r; subst r₀
    exact congrArg (fun z : TangentSpace 𝓘(ℝ, EB) q₀ => (z : EB))
      ((trB.continuousLinearEquivAt ℝ q₀ _).symm_apply_apply u)
  change @Eq EB _ _
  exact (haux hFxq hFx0 hmemB' _).trans (transport_clm_apply (hfix _ _) _ v).symm

private theorem torusIsotropyCLM_eq_id_imp
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀) (x : ℝ × ℝ)
    (h : torusIsotropyCLM EB act q₀ hfix x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀)) :
    mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀ =
      (hfix (2 * Real.pi * x.1) (2 * Real.pi * x.2)) ▸
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) := by
  have haux : ∀ {r : B} (hr : r = q₀)
      (T : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) r),
      (hr.symm ▸ T : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) →
      T = hr ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) := by
    rintro _ rfl _ h'; exact h'
  exact haux (hfix _ _) _ h

/-- No horizon point `q : S.H` can be a torus fixed point (`Φ₁ = Φ₂ = 0`), because a faithful
`U(1)²` linear isotropy action cannot embed into `SO(3)`. -/
theorem horizon_no_fixed_point (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    ¬ (S.Φ₁ (S.horizonEmb q) = 0 ∧ S.Φ₂ (S.horizonEmb q) = 0) := by
  rintro ⟨h1, h2⟩
  have hfixH : ∀ θ₁ θ₂ : ℝ, axialH S θ₁ θ₂ q = q := fun θ₁ θ₂ =>
    horizonEmb_inj S
      (by rw [horizonEmb_axialH, axialFlow_fix_of_Φ_zero S h1 h2])
  let B : TangentSpace 𝓘(ℝ, Vec3) q →ₗ[ℝ] TangentSpace 𝓘(ℝ, Vec3) q →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((gH S).form q u).toLinearMap
      map_add' := fun u v => by ext w; simp
      map_smul' := fun c u => by ext w; simp }
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_posDef B
    (fun u v => (gH S).symmetric q u v) (fun v hv => gH_pos S q hv)
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q) = 3 := by
    change Module.finrank ℝ Vec3 = 3; simp [Vec3]
  let b3 : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := b.reindex (finCongr hdim)
  have hb3 : ∀ i j : Fin 3, (gH S).form q (b3 i) (b3 j) = if i = j then 1 else 0 := fun i j => by
    have := hb ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    simpa [b3, B] using this
  let L := torusIsotropyCLM Vec3 (axialH S) q hfixH
  let ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x i j =>
    (gH S).form q (b3 i) (L x (b3 j))
  have hL_orth : ∀ x u v, (gH S).form q (L x u) (L x v) = (gH S).form q u v :=
    torusIsotropyCLM_isom (gH S) (axialH S) q hfixH (fun θ₁ θ₂ => axialH_isom S θ₁ θ₂ q)
  have hL_repr : ∀ x w, L x w = ∑ i : Fin 3, (gH S).form q (b3 i) (L x w) • b3 i := by
    intro x w
    conv_lhs => rw [← b3.sum_repr (L x w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hpair : (gH S).form q (b3 i) (L x w) = b3.repr (L x w) i := by
      conv_lhs => rw [← b3.sum_repr (L x w)]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hb3]
      simp
    exact hpair.symm
  have hρ_orth : ∀ x, (ρ x)ᵀ * ρ x = 1 := by
    intro x; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ρ]
    have h1 := hL_orth x (b3 i) (b3 j)
    rw [hb3 i j] at h1
    rw [← h1]
    conv_rhs => rw [hL_repr x (b3 i)]
    rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hL0 : L (0, 0) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) :=
    torusIsotropyCLM_zero (axialH S) q hfixH (axialH_zero S)
  have hρ0 : ρ (0, 0) = 1 := by
    ext i j
    simp only [ρ, Matrix.one_apply, hL0, ContinuousLinearMap.id_apply, hb3 i j]
  have hL_add : ∀ x y, L (x + y) = (L x).comp (L y) :=
    torusIsotropyCLM_add (axialH S) q hfixH (axialH_add S) fun θ₁ θ₂ =>
      ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
        (by simp) q
  have hρ_add : ∀ x y, ρ (x + y) = ρ x * ρ y := by
    intro x y; ext i j
    simp only [ρ, hL_add, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
    conv_lhs => rw [hL_repr y (b3 j), map_sum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have hρ_per : ∀ (x : ℝ × ℝ) (m n : ℤ), ρ (x.1 + m, x.2 + n) = ρ x := fun x m n => by
    have hLeq := torusIsotropyCLM_per (EB := Vec3) (axialH S) q hfixH (axialH_period₁ S) (axialH_period₂ S) x m n
    ext i j; simp only [ρ, L, hLeq]
  have hρ_cont : Continuous ρ := by
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    exact ((gH S).form q (b3 i)).continuous.comp
      (torusIsotropyCLM_continuous (axialH S) (axialH_smooth S) q hfixH (b3 j))
  have hSO3 := isSO3_of_continuous_orth_rep ρ hρ_cont hρ_orth hρ0
  obtain ⟨x, hx1, hxnot⟩ := OrbitSpace.no_injective_torus_in_so3 ρ hSO3 hρ0 hρ_add hρ_per
  have hLx_id : L x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
    ext v
    rw [← b3.sum_repr v, map_sum, ContinuousLinearMap.id_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; congr 1
    rw [hL_repr x (b3 j)]
    have hrow : ∀ i : Fin 3, (gH S).form q (b3 i) (L x (b3 j)) = if i = j then 1 else 0 := fun i => by
      have := congrFun (congrFun hx1 i) j
      simpa [ρ, Matrix.one_apply] using this
    simp [hrow]
  obtain ⟨m, n, hm, hn⟩ := axialH_fix_tangent_imp_period S (hfixH _ _)
    (torusIsotropyCLM_eq_id_imp (axialH S) q hfixH x hLx_id)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact hxnot ⟨m, n, mul_left_cancel₀ h2pi hm, mul_left_cancel₀ h2pi hn⟩

/-- Every torus fixed point (`axisCorners S`) lies strictly in the interior `S.slice ∩ S.exterior`. -/
theorem axisCorners_subset_exterior (S : SmoothVacuumBlackHoleExterior) :
    axisCorners S ⊆ S.slice ∩ S.exterior := by
  rintro p ⟨hpSlice, h1, h2⟩
  refine ⟨hpSlice, ?_⟩
  rcases S.slice_subset hpSlice with hpExt | hpHor
  · exact hpExt
  · exfalso
    have hpFr : p ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) :=
      ⟨hpSlice, hpHor.1⟩
    rw [← S.horizonEmb_range] at hpFr
    obtain ⟨q, rfl⟩ := hpFr
    exact horizon_no_fixed_point S q ⟨h1, h2⟩

/-- At an axis-axis corner `q₀ : S.SliceInt`, no nonzero tangent vector in `T_{q₀} SliceInt`
is fixed by the entire `U(1)²` linear isotropy representation. -/
theorem axisCorner_no_fixed_tangent (S : SmoothVacuumBlackHoleExterior)
    (q₀ : S.SliceInt) (hfixS : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀)
    (w : TangentSpace 𝓘(ℝ, Coord4) q₀)
    (hw_fix : ∀ θ₁ θ₂ : ℝ, mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ w =
      hfixS θ₁ θ₂ ▸ w) :
    w = 0 := by
  by_contra hw_ne
  let W : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) :=
    LinearMap.ker ((gSlice S).form q₀ w).toLinearMap
  have hdimW : Module.finrank ℝ W = 3 := by
    have hsurj : Function.Surjective ((gSlice S).form q₀ w).toLinearMap := by
      intro r
      have hpos : 0 < (gSlice S).form q₀ w w := gSlice_pos S q₀ hw_ne
      refine ⟨(r / (gSlice S).form q₀ w w) • w, ?_⟩
      simp [hpos.ne']
    have hkr := LinearMap.finrank_range_add_finrank_ker ((gSlice S).form q₀ w).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hkr
    have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
      change Module.finrank ℝ Coord4 = 4; simp [Coord4]
    have h1' : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [h1', h4] at hkr
    change 1 + Module.finrank ℝ W = 4 at hkr
    omega
  let BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => (gSlice S).form q₀ u.1 v.1
          map_add' := fun v₁ v₂ => by simp
          map_smul' := fun c v => by simp }
      map_add' := fun u₁ u₂ => by ext v; simp
      map_smul' := fun c u => by ext v; simp }
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_posDef BW
    (fun u v => (gSlice S).symmetric q₀ u.1 v.1)
    (fun v hv => gSlice_pos S q₀ (fun h => hv (Subtype.ext h)))
  let b3 : Module.Basis (Fin 3) ℝ W := b.reindex (finCongr hdimW)
  have hb3 : ∀ i j : Fin 3, (gSlice S).form q₀ (b3 i).1 (b3 j).1 = if i = j then 1 else 0 := fun i j => by
    have := hb ((finCongr hdimW).symm i) ((finCongr hdimW).symm j)
    simpa [b3, BW] using this
  let L := torusIsotropyCLM Coord4 (axialSlice S) q₀ hfixS
  have hL_orth : ∀ x u v, (gSlice S).form q₀ (L x u) (L x v) = (gSlice S).form q₀ u v :=
    torusIsotropyCLM_isom (gSlice S) (axialSlice S) q₀ hfixS (fun θ₁ θ₂ => axialSlice_isom S θ₁ θ₂ q₀)
  have hLw : ∀ x, L x w = w := fun x => by
    have haux : ∀ {r : S.SliceInt} (hr : r = q₀)
        (T : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) r)
        (T₀ : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q₀),
        HEq T₀ T → HEq (T w) w → T₀ w = w := by
      rintro _ rfl T T₀ hT hTw
      have h1 := eq_of_heq hT; subst h1; exact eq_of_heq hTw
    refine haux (hfixS (2 * Real.pi * x.1) (2 * Real.pi * x.2))
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀)
      (L x) ?_ ?_
    · unfold L torusIsotropyCLM
      exact heq_of_eq_rec _ _
    · rw [hw_fix (2 * Real.pi * x.1) (2 * Real.pi * x.2)]
      exact heq_of_eq_rec _ _
  have hLW : ∀ x (u : W), L x u.1 ∈ W := fun x u => by
    change (gSlice S).form q₀ w (L x u.1) = 0
    rw [← hLw x, hL_orth]
    exact u.2
  let ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x i j =>
    (gSlice S).form q₀ (b3 i).1 (L x (b3 j).1)
  have hLW_repr : ∀ x (u : W), L x u.1 = ∑ i : Fin 3, (gSlice S).form q₀ (b3 i).1 (L x u.1) • (b3 i).1 := by
    intro x u
    let lu : W := ⟨L x u.1, hLW x u⟩
    have h1 : lu = ∑ i : Fin 3, b3.repr lu i • b3 i := (b3.sum_repr lu).symm
    have hval : L x u.1 = ∑ i : Fin 3, b3.repr lu i • (b3 i).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
    conv_lhs => rw [hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hp : (gSlice S).form q₀ (b3 i).1 (L x u.1) = b3.repr lu i := by
      rw [hval, map_sum]
      simp only [map_smul, smul_eq_mul, hb3]
      simp
    exact hp.symm
  have hρ_orth : ∀ x, (ρ x)ᵀ * ρ x = 1 := by
    intro x; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ρ]
    have h1 := hL_orth x (b3 i).1 (b3 j).1
    rw [hb3 i j] at h1
    rw [← h1]
    conv_rhs => rw [hLW_repr x (b3 i)]
    rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hL0 : L (0, 0) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) :=
    torusIsotropyCLM_zero (axialSlice S) q₀ hfixS (axialSlice_zero S)
  have hρ0 : ρ (0, 0) = 1 := by
    ext i j
    simp only [ρ, Matrix.one_apply, hL0, ContinuousLinearMap.id_apply, hb3 i j]
  have hL_add : ∀ x y, L (x + y) = (L x).comp (L y) :=
    torusIsotropyCLM_add (axialSlice S) q₀ hfixS (axialSlice_add S) fun θ₁ θ₂ =>
      ((axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
        (by simp) q₀
  have hρ_add : ∀ x y, ρ (x + y) = ρ x * ρ y := by
    intro x y; ext i j
    simp only [ρ, hL_add, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
    conv_lhs => rw [hLW_repr y (b3 j), map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  have hρ_per : ∀ (x : ℝ × ℝ) (m n : ℤ), ρ (x.1 + m, x.2 + n) = ρ x := fun x m n => by
    have hLeq := torusIsotropyCLM_per (EB := Coord4) (axialSlice S) q₀ hfixS (axialSlice_period₁ S) (axialSlice_period₂ S) x m n
    ext i j; simp only [ρ, L, hLeq]
  have hρ_cont : Continuous ρ := by
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    exact ((gSlice S).form q₀ (b3 i).1).continuous.comp
      (torusIsotropyCLM_continuous (axialSlice S) (axialSlice_smooth S) q₀ hfixS (b3 j).1)
  have hSO3 := isSO3_of_continuous_orth_rep ρ hρ_cont hρ_orth hρ0
  obtain ⟨x, hx1, hxnot⟩ := OrbitSpace.no_injective_torus_in_so3 ρ hSO3 hρ0 hρ_add hρ_per
  have hLx_id : L x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) := by
    ext v
    have hpos : 0 < (gSlice S).form q₀ w w := gSlice_pos S q₀ hw_ne
    let c := (gSlice S).form q₀ w v / (gSlice S).form q₀ w w
    let u : W := ⟨v - c • w, by
      change (gSlice S).form q₀ w (v - c • w) = 0
      simp only [map_sub, map_smul, smul_eq_mul, c]
      field_simp [hpos.ne']; ring⟩
    have hv_eq : v = c • w + u.1 := by simp [u]
    rw [hv_eq, map_add, map_smul, hLw x, ContinuousLinearMap.id_apply]
    congr 1
    have h1 : u = ∑ j : Fin 3, b3.repr u j • b3 j := (b3.sum_repr u).symm
    have hval : u.1 = ∑ j : Fin 3, b3.repr u j • (b3 j).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
    conv_lhs => rw [hval, map_sum]
    conv_rhs => rw [hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; congr 1
    rw [hLW_repr x (b3 j)]
    have hrow : ∀ i : Fin 3, (gSlice S).form q₀ (b3 i).1 (L x (b3 j).1) = if i = j then 1 else 0 := fun i => by
      have := congrFun (congrFun hx1 i) j
      simpa [ρ, Matrix.one_apply] using this
    simp [hrow]
  obtain ⟨m, n, hm, hn⟩ := axialSlice_fix_tangent_imp_period S (hfixS _ _)
    (torusIsotropyCLM_eq_id_imp (axialSlice S) q₀ hfixS x hLx_id)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact hxnot ⟨m, n, mul_left_cancel₀ h2pi hm, mul_left_cancel₀ h2pi hn⟩

/-- At any axis-axis corner `p₀ = S.sliceMarking.map q₀ ∈ axisCorners S`, the stationary Killing
vector `S.T p₀` is strictly timelike and orthogonal to `T_{p₀} slice`. -/
theorem axisCorner_T_orthogonal_and_timelike (S : SmoothVacuumBlackHoleExterior)
    (q₀ : S.SliceInt) (h1 : S.Φ₁ (S.sliceMarking.map q₀) = 0)
    (h2 : S.Φ₂ (S.sliceMarking.map q₀) = 0) :
    S.g.form (S.sliceMarking.map q₀) (S.T (S.sliceMarking.map q₀)) (S.T (S.sliceMarking.map q₀)) < 0 ∧
    ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
      S.g.form (S.sliceMarking.map q₀) (S.T (S.sliceMarking.map q₀))
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) = 0 := by
  let p₀ := S.sliceMarking.map q₀
  have hfixS : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ := fun θ₁ θ₂ =>
    S.sliceMarking.embedded.isEmbedding.injective
      (by rw [sliceMarking_axialSlice, axialFlow_fix_of_Φ_zero S h1 h2])
  -- Project `S.T p₀` orthogonally onto `T_{q₀} SliceInt` via an orthonormal basis of `(gSlice S).form q₀`
  let α : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] ℝ :=
    (S.g.form p₀ (S.T p₀)).comp (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀)
  let B4 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((gSlice S).form q₀ u).toLinearMap
      map_add' := fun u v => by ext z; simp
      map_smul' := fun c u => by ext z; simp }
  obtain ⟨b4, hb4⟩ := exists_orthonormalBasis_of_posDef B4
    (fun u v => (gSlice S).symmetric q₀ u v) (fun v hv => gSlice_pos S q₀ hv)
  let w : TangentSpace 𝓘(ℝ, Coord4) q₀ := ∑ i, α (b4 i) • b4 i
  have hw_pair : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀, (gSlice S).form q₀ w v = α v := by
    intro v
    rw [← b4.sum_repr v, map_sum]
    simp only [w, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
      smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ i, (gSlice S).form q₀ (b4 i) (b4 j) = if i = j then 1 else 0 := fun i => hb4 i j
    simp [h1]
  -- `w` is fixed by every `mfderiv (axialSlice S θ₁ θ₂) q₀`
  have hw_fix : ∀ θ₁ θ₂ : ℝ,
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ w = hfixS θ₁ θ₂ ▸ w := by
    intro θ₁ θ₂
    have hsm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
      (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
    -- Test pairing against every `v : T_{q₀} SliceInt`
    have haux : ∀ {r : S.SliceInt} (hr : r = q₀)
        (L : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) r)
        (_hsurj : Function.Surjective L)
        (u : TangentSpace 𝓘(ℝ, Coord4) r),
        (∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
          (gSlice S).form r u (L v) = (gSlice S).form q₀ w (hr.symm ▸ L v)) →
        HEq u w := by
      intro r hr L hsurj u hpair
      subst r
      apply heq_of_eq
      apply (gSlice S).eq_of_form_eq
      intro z
      obtain ⟨v, rfl⟩ := hsurj z
      exact hpair v
    have hsurjL : Function.Surjective
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀) :=
      ((gSlice S).mfderiv_isInvertible_of_metric_isometry (gSlice S)
        (axialSlice S θ₁ θ₂) rfl (fun r u v => (axialSlice_isom S θ₁ θ₂ r u v).symm) q₀).surjective
    apply eq_of_heq
    refine (haux (hfixS θ₁ θ₂) _ hsurjL
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ w) fun v => ?_).trans
      (HEq.symm (by exact heq_of_eq_rec _ _))
    rw [axialSlice_isom S θ₁ θ₂ q₀ w v, hw_pair v]
    -- Show `α v = α (L_θ v)` using `S.axial_isom` and `mfderiv_axialFlow_T`
    have hT_inv : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p₀ (S.T p₀) =
        S.T (S.axialFlow θ₁ θ₂ p₀) := mfderiv_axialFlow_T S θ₁ θ₂ p₀
    have hcomp : S.sliceMarking.map ∘ axialSlice S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map :=
      funext (sliceMarking_axialSlice S θ₁ θ₂)
    have hch : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (axialSlice S θ₁ θ₂ q₀)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) := by
      have h1 := mfderiv_comp_apply q₀ (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
        (hsm.mdifferentiable (by simp) _) v
      have h2 := mfderiv_comp_apply q₀ ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
        (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) v
      have h3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) q₀ v =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map) q₀ v := by
        rw [hcomp]
      rw [← h1, h3, h2]
    have hrhs : (gSlice S).form q₀ w
        ((hfixS θ₁ θ₂).symm ▸ mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v) =
        S.g.form (S.axialFlow θ₁ θ₂ p₀) (S.T (S.axialFlow θ₁ θ₂ p₀))
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (axialSlice S θ₁ θ₂ q₀)
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v)) := by
      rw [hw_pair]
      have haux2 : ∀ {r : S.SliceInt} {p' : S.M} (hr : r = q₀) (hp' : S.sliceMarking.map r = p')
          (z : TangentSpace 𝓘(ℝ, Coord4) r),
          α (hr.symm ▸ z) = S.g.form p' (S.T p')
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map r z : Coord5) := by
        rintro _ _ rfl rfl z; rfl
      exact haux2 (hfixS θ₁ θ₂) (sliceMarking_axialSlice S θ₁ θ₂ q₀)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v)
    rw [hrhs, hch, ← hT_inv, S.axial_isom θ₁ θ₂ p₀]
    rfl
  have hw0 : w = 0 := axisCorner_no_fixed_tangent S q₀ hfixS w hw_fix
  have horth : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
      S.g.form p₀ (S.T p₀) (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) = 0 := fun v => by
    have := hw_pair v
    rw [hw0, map_zero] at this
    exact this.symm
  -- Hence `S.T p₀ = c • S.sliceMarking.normal q₀` with `c ≠ 0`
  let c : ℝ := -S.g.form p₀ (S.sliceMarking.normal q₀) (S.T p₀)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (S.slice_T_transverse q₀)
  have hT_eq : S.T p₀ = c • S.sliceMarking.normal q₀ := by
    let u := S.T p₀ - c • S.sliceMarking.normal q₀
    have hu_n : S.g.form p₀ (S.sliceMarking.normal q₀) u = 0 := by
      simp only [p₀, u, map_sub, map_smul, smul_eq_mul, S.sliceMarking.unit q₀, c]; ring
    have hu_sl : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
        S.g.form p₀ u (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) = 0 := fun v => by
      simp only [p₀, u, map_sub, map_smul, sub_apply,
        smul_apply, smul_eq_mul, horth v, S.sliceMarking.orth q₀ v, mul_zero,
        sub_zero]
    -- Show `u` is orthogonal to `u` (in fact `u = 0` since `u` is orthogonal to both `normal` and `range d(sliceMarking)`)
    have hu_zero : u = 0 := by
      -- Since `u` is orthogonal to `normal q₀`, either `u = 0` or `0 < g(u, u)`
      -- Also `u` is orthogonal to every vector of `T_{p₀} M = ℝ normal q₀ ⊕ range d(sliceMarking)`!
      apply S.g.eq_of_form_eq
      intro z
      rw [map_zero]
      -- Decompose `z = a • normal q₀ + d(sliceMarking.map) v`
      let U : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) :=
        LinearMap.range (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀).toLinearMap
      let V : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) :=
        Submodule.span ℝ {S.sliceMarking.normal q₀}
      have hdisj : Disjoint V U := by
        rw [Submodule.disjoint_def]
        intro x hxV hxU
        rw [Submodule.mem_span_singleton] at hxV; rcases hxV with ⟨a, rfl⟩
        rcases hxU with ⟨v, hv⟩
        have h0 : S.g.form p₀ (S.sliceMarking.normal q₀) (a • S.sliceMarking.normal q₀) = 0 := by
          rw [← hv]; exact S.sliceMarking.orth q₀ v
        rw [map_smul, smul_eq_mul, S.sliceMarking.unit q₀] at h0
        have ha : a = 0 := by linarith
        simp [ha]
      have hn_ne : S.sliceMarking.normal q₀ ≠ 0 := fun h => by
        have := S.sliceMarking.unit q₀; rw [h, map_zero] at this; norm_num at this
      have hsup : V ⊔ U = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq V U
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hn_ne,
          LinearMap.finrank_range_of_inj (S.sliceMarking.embedded.isImmersion.mfderiv_injective (by simp) q₀)] at h1
        have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
          change Module.finrank ℝ Coord4 = 4; simp [Coord4]
        have h5 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) = 5 := by
          change Module.finrank ℝ Coord5 = 5; simp [Coord5]
        omega
      have hz : z ∈ V ⊔ U := hsup.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨x, hxV, y, hyU, rfl⟩
      rw [Submodule.mem_span_singleton] at hxV; rcases hxV with ⟨a, rfl⟩
      rcases hyU with ⟨v, rfl⟩
      rw [map_add, map_smul, smul_eq_mul, S.g.symmetric p₀ u (S.sliceMarking.normal q₀),
        hu_n, mul_zero, zero_add]
      exact hu_sl v
    exact sub_eq_zero.mp hu_zero
  refine ⟨?_, horth⟩
  rw [hT_eq, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
    S.sliceMarking.unit q₀]
  have : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  nlinarith

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
