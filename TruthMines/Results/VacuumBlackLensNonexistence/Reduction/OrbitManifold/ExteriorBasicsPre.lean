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

theorem heq_of_eq_rec {α : Type*} {a b : α} {motive : (x : α) → a = x → Type}
    (x : motive a rfl) (h : a = b) : HEq (@Eq.rec α a motive x b h) x := by
  cases h; rfl

private theorem transport_vec_coe_symm
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    {p q : B} (h : q = p) (v : TangentSpace 𝓘(ℝ, EB) p) :
    @Eq EB (h ▸ v : TangentSpace 𝓘(ℝ, EB) q) v := by
  subst h; rfl

theorem transport_clm_apply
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

theorem mfderiv_apply_coe_eq_of_point_eq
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
theorem trivializationAt_prod_same_second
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


end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
