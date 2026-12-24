module

public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.CausalDiamond
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Local speed bounds on the genuine future causal cone

The cone is a closed subset of the actual tangent bundle. A chart time covector
that is positive on its nonzero vectors at one point bounds the whole nearby
family without assuming a coordinate expression for the metric.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {V H M W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
  {G : LorentzianMetric I M}

/-- Continuity of the actual metric pairing on tangent vectors varying over a
continuous base map, even when their parameter is not a manifold. -/
theorem PseudoRiemannianMetric.continuous_pair {Y : Type*} [TopologicalSpace Y]
    (g : PseudoRiemannianMetric I M) {b : Y → M} (cb : Continuous b)
    {v w : (y : Y) → TangentSpace I (b y)}
    (cv : Continuous (fun y => TotalSpace.mk' V (b y) (v y)))
    (cw : Continuous (fun y => TotalSpace.mk' V (b y) (w y))) :
    Continuous (fun y => g.form (b y) (v y) (w y)) := by
  have field : Continuous (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b y)
      (g.form (b y) (v y) (w y))) :=
    (g.smooth_form.continuous.comp cb).clm_bundle_apply₂ cv cw
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp field)

/-- The native future causal cone is closed in the actual tangent bundle,
including the zero section. -/
theorem TimeOrientation.isClosed_future_cone (T : TimeOrientation G) :
    IsClosed {z : TangentBundle I M | G.FutureCausalAt (T.field z.1) z.2} := by
  have cp := FiberBundle.continuous_proj V (TangentSpace I : M → Type _)
  have ci : Continuous (fun z : TangentBundle I M => TotalSpace.mk' V z.1 z.2) := continuous_id
  exact (isClosed_le (G.toPseudoRiemannianMetric.continuous_pair cp ci ci) continuous_const).inter
    (isClosed_le (G.toPseudoRiemannianMetric.continuous_pair cp (T.continuous.comp cp) ci) continuous_const)

/-- Compactness of the normalized family of *actual* future cones in smooth
coordinates yields a uniform speed bound on an open neighborhood. The only
pointwise condition is strict positivity of the proposed time covector. -/
theorem TimeOrientation.chart_cone_speed (T : TimeOrientation G)
    (e : OpenPartialHomeomorph M W)
    (smooth : ContMDiffOn 𝓘(ℝ,W) I ∞ (e.symm : W → M) e.target)
    {p : W} (hp : p ∈ e.target) (l : W →L[ℝ] ℝ)
    (positive : ∀ v : W, v ≠ 0 →
      G.FutureCausalAt (T.field (e.symm p)) (mfderiv 𝓘(ℝ,W) I e.symm p v) → 0 < l v) :
    ∃ U : Set W, IsOpen U ∧ p ∈ U ∧ U ⊆ e.target ∧ ∃ c : ℝ, 0 < c ∧
      ∀ q ∈ U, ∀ v : W, G.FutureCausalAt (T.field (e.symm q))
        (mfderiv 𝓘(ℝ,W) I e.symm q v) → ‖v‖ ≤ c * l v := by
  let lift (z : e.target × W) : TangentBundle 𝓘(ℝ,W) W := TotalSpace.mk' W z.1.1 z.2
  let F := tangentMap 𝓘(ℝ,W) I e.symm ∘ lift
  have cl : Continuous lift := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,W)).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have cf : Continuous F := continuous_iff_continuousAt.2 fun z =>
    (((smooth.contMDiffAt (e.open_target.mem_nhds z.1.2)).continuousAt_tangentMap
      (x₀ := lift z) (by simp)).comp cl.continuousAt)
  let C := F ⁻¹' {z : TangentBundle I M | G.FutureCausalAt (T.field z.1) z.2}
  have scl : IsClosed C := T.isClosed_future_cone.preimage cf
  have hom (q : e.target) (v : W) (h : (q,v) ∈ C) (a : ℝ) (ha : 0 < a) : (q,a • v) ∈ C := by
    let d : W →L[ℝ] TangentSpace I (e.symm q.1) := mfderiv 𝓘(ℝ,W) I e.symm q.1
    change G.FutureCausalAt (T.field (e.symm q.1)) (d v) at h
    change G.FutureCausalAt (T.field (e.symm q.1)) (d (a • v))
    rw [map_smul]
    constructor
    · simpa only [map_smul, smul_apply, smul_eq_mul] using
        (mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonneg_of_nonpos ha.le h.1))
    · simpa only [map_smul, smul_eq_mul] using (mul_nonpos_of_nonneg_of_nonpos ha.le h.2)
  obtain ⟨B,nB,c,hc,speed⟩ := CausalDiamond.cone_speed_near_future C scl hom l (⟨p,hp⟩ : e.target)
    (fun v hv cone => positive v (fun eq => by simp [eq] at hv) cone)
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.1 nB
  refine ⟨Subtype.val '' O,e.open_target.isOpenMap_subtype_val _ op,⟨⟨p,hp⟩,mem,rfl⟩,
    fun _ ⟨x,_,eq⟩ => eq ▸ x.2,c,hc,?_⟩
  rintro _ ⟨q,hq,rfl⟩ v hv
  exact speed q (sub hq) v hv

end
end TruthMines.Core.Geometry.Lorentzian
