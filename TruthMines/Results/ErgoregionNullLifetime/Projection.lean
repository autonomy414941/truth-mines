module

public import TruthMines.Results.ErgoregionNullLifetime.Phase

/-! Tangent vectors at a limiting normal are limits of leaf tangents. The
projection is made in an arbitrary transverse direction. The geodesic
flow then supplies actual variations in the closure. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}
variable {k : TangentSpace 𝓘(ℝ,E) p}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem pair_at (g : PseudoRiemannianMetric I₀ M)
    {v : (z : TM) → TangentSpace I₀ z.1} {u : TM}
    (cv : ContinuousAt (fun z => TotalSpace.mk' E z.1 (v z)) u) :
    ContinuousAt (fun z : TM => g.form z.1 z.2 (v z)) u := by
  have cp : Continuous (fun z : TM => z.1) := continuous_proj E _
  have ci : ContinuousAt (fun z : TM => TotalSpace.mk' E z.1 z.2) u := continuousAt_id
  have field : ContinuousAt (fun z : TM => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.1
      (g.form z.1 z.2 (v z))) u :=
    (g.smooth_form.continuous.comp cp).continuousAt.clm_bundle_apply₂ ci cv
  exact ((Bundle.Trivial.homeomorphProd M ℝ).continuous.continuousAt.comp field).snd

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem combination {v w : (z : TM) → TangentSpace I₀ z.1} {u : TM}
    {f : TM → ℝ} (cv : ContinuousAt (fun z => TotalSpace.mk' E z.1 (v z)) u)
    (cw : ContinuousAt (fun z => TotalSpace.mk' E z.1 (w z)) u) (cf : ContinuousAt f u) :
    ContinuousAt (fun z => TotalSpace.mk' E z.1 (v z - f z • w z)) u := by
  let e := trivializationAt E (TangentSpace I₀) u.1
  have pb : u.1 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) _
  rw [continuousAt_totalSpace E] at cv cw ⊢
  refine ⟨cv.1,(cv.2.sub (cf.smul cw.2)).congr_of_eventuallyEq ?_⟩
  filter_upwards [cv.1.preimage_mem_nhds (e.open_baseSet.mem_nhds pb)] with z hz
  let L := IsLinearMap.mk' _ (e.linear ℝ hz)
  change L (v z - f z • w z) = L (v z) - f z • L (w z)
  rw [map_sub,map_smul]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem projected (g : PseudoRiemannianMetric I₀ M) (nk : k ≠ 0)
    (v : TangentSpace I₀ p) (hv : g.form p k v = 0) :
    let u := TotalSpace.mk' E p k
    ∃ V : (z : TM) → TangentSpace I₀ z.1,
      ContinuousAt (fun z => TotalSpace.mk' E z.1 (V z)) u ∧ V u = v ∧
      ∀ᶠ z in 𝓝 u, z.2 ≠ 0 ∧ g.form z.1 z.2 (V z) = 0 := by
  obtain ⟨w,hw⟩ : ∃ w, g.form p k w ≠ 0 := by
    by_contra! h
    exact nk (g.eq_of_form_eq (by intro v; rw [h,map_zero,zero_apply]))
  let u := TotalSpace.mk' E p k
  let W := fun (a : TangentSpace I₀ p) (z : TM) => extend E a z.1
  let F := fun (a : TangentSpace I₀ p) (z : TM) => g.form z.1 z.2 (W a z)
  have cv (a) : ContinuousAt (fun z => TotalSpace.mk' E z.1 (W a z)) u := by
    obtain ⟨s,h,sm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E a
    exact (sm.contMDiffAt h).continuousAt.comp (x := u) (f := fun z : TM => z.1)
      (continuous_proj E _).continuousAt
  have cf (a) : ContinuousAt (F a) u := pair_at g (cv a)
  have h : F w u ≠ 0 := by simpa only [F,W,u,extend_apply_self] using hw
  refine ⟨fun z => W v z - (F v z / F w z) • W w z,
    combination (cv v) (cv w) ((cf v).div (cf w) h),?_,?_⟩
  · simp only [F,W,extend_apply_self,hv,zero_div,zero_smul,sub_zero]
  · filter_upwards [(cf w).eventually_ne h] with z hz
    refine ⟨fun e => hz (by dsimp only [F]; rw [e,map_zero,zero_apply]),?_⟩
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (F v z) hz).symm

variable (leaf : NullLeaf g D hs T N S)

include leaf in
theorem tangent_stays (inc : Incident N S p k) (nk : k ≠ 0)
    (v : TangentSpace I₀ p) (hv : g.form p k v = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), maximalGeodesic D hs (TotalSpace.mk' E p v) s ∈ closure S := by
  let u := TotalSpace.mk' E p k
  let w := TotalSpace.mk' E p v
  let F := maximalGeodesicFlow D hs
  obtain ⟨V,cv,eq,orth⟩ := projected g nk v hv
  let P := fun z : TM => TotalSpace.mk' E z.1 (V z)
  have pu : P u = w := congrArg (TotalSpace.mk' E p) eq
  filter_upwards [(geodesicTimeDomain_open D hs w).mem_nhds
    (geodesicTimeDomain_zero D hs w)] with t dt
  have op := F.open_domain.mem_nhds (show (t,P u) ∈ F.domain by rw [pu]; exact dt)
  have cp : ContinuousAt (fun z => (t,P z)) u := continuousAt_const.prodMk cv
  have cf : ContinuousAt (fun z => F.flow t (P z)) u :=
    (F.smooth.continuousOn.continuousAt op).comp (f := fun z => (t,P z)) cp
  change (F.flow t w).1 ∈ closure S
  rw [← pu]
  apply closure_map_at (f := fun z => (F.flow t (P z)).1) inc
    ((continuous_proj E _).continuousAt.comp (f := fun z => F.flow t (P z)) cf)
  filter_upwards [orth,cp.preimage_mem_nhds op] with z ho dz hz
  obtain ⟨n,o⟩ := ho
  obtain ⟨hx,r,hr⟩ := hz
  have rn : r ≠ 0 := fun e => n (by rw [hr,e,zero_smul])
  rw [hr,map_smul,smul_apply,smul_eq_mul] at o
  exact ((leaf _ hx).2.2.2.2 _ ((mul_eq_zero.mp o).resolve_left rn) t dz).1

end TruthMines.Results.ErgoregionNullLifetime
