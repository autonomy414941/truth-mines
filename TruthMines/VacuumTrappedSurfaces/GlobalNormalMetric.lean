module

public import TruthMines.VacuumTrappedSurfaces.ProductNormalPatch
public import TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing
public import TruthMines.VacuumTrappedSurfaces.VacuumIsometryDescent

/-!
# Gluing the actual normal-coordinate metrics near the whole initial section

A locally finite shrinking selects one representative of the common tensor
germs near the entire zero section. No arbitrary weighted sum of Lorentzian
metrics is used, and there is no uniform positive time or compactness
hypothesis on the spatial manifold.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.NormalDevelopment
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "ST₃" => ℝ × Vec3
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "J₄" => 𝓘(ℝ,ST₃)
local notation "B₄" => Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ} {p r : S}

/-- The underlying fibre values, for gluing by literal equality of germs; smoothness
continues to use the native varying tensor bundle. -/
def LocalDevelopment.normalCoefficients (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) : ℝ × S → B₄ :=
  fun q => P.normalForm A q

def LocalDevelopment.normalDomain (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) : TopologicalSpace.Opens (ℝ × S) :=
  ⟨(P.normalMap A).source ∩ Prod.snd ⁻¹' (P.spatialPatch : Set S),
    (P.normalMap A).open_source.inter (P.spatialPatch.isOpen.preimage continuous_snd)⟩

theorem LocalDevelopment.center_in_normalDomain (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) : ((0:ℝ),p) ∈ P.normalDomain A :=
  ⟨⟨⟨⟨mem_univ _,P.center⟩,A.center⟩,A.target_subset (A.chart.map_source A.center)⟩,P.mem_spatialPatch⟩

/-- Genuine equality of the pullback sections in the native tangent bundle.
Their coordinate representatives may involve genuinely different spatial
differentials; these are compared by the chain rule, not identified. -/
theorem LocalDevelopment.normal_germs_agree (P : LocalDevelopment h k p)
    (Q : LocalDevelopment h k r) (data : SmoothVacuumData h k)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p))
    (B : CoordinateGeodesicChart Q.metric Q.ambientChart (Q.spatial r))
    (s : S) (ps : ((0:ℝ),s) ∈ P.normalDomain A) (qs : ((0:ℝ),s) ∈ Q.normalDomain B) :
    (P.normalCoefficients A) =ᶠ[𝓝 ((0:ℝ),s)] (Q.normalCoefficients B) := by
  let la := productLabel P.spatial
  let lb := productLabel Q.spatial
  let κ := P.spatial.symm.trans Q.spatial
  let K := spatialChange (κ : Vec3 → Vec3)
  have smoothκ {y : Vec3} (hy : y ∈ κ.source) : ContDiffAt ℝ ∞ (κ : Vec3 → Vec3) y :=
    ((contMDiffAt_of_mem_maximalAtlas Q.atlas hy.2).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas P.atlas hy.1)).contDiffAt
  have chartEq {q : ℝ × S} (h : q.2 ∈ P.spatial.source) : K (la q) = lb q :=
    Prod.ext rfl (congrArg (fun z : S => Q.spatial z) (P.spatial.left_inv h))
  have comp := P.normal_pairings_on_overlap Q data A B s ps.2 qs.2 ps.1.1.2 qs.1.1.2
  have near : Tendsto (la : ℝ × S → ST₃) (𝓝 ((0:ℝ),s)) (𝓝 ((0:ℝ),P.spatial s)) :=
    la.continuousOn.continuousAt (la.open_source.mem_nhds ps.1.1.1) |>.tendsto
  filter_upwards [near comp,(P.normalDomain A).isOpen.mem_nhds ps,(Q.normalDomain B).isOpen.mem_nhds qs] with q eq pq qq
  have psrc : q.2 ∈ P.spatial.source := pq.2.1
  have qsrc : q.2 ∈ Q.spatial.source := qq.2.1
  have dκ : (la q).2 ∈ κ.source := by
    change P.spatial q.2 ∈ P.spatial.target ∧ P.spatial.symm (P.spatial q.2) ∈ Q.spatial.source
    rw [P.spatial.left_inv psrc]
    exact ⟨P.spatial.map_source psrc,qsrc⟩
  have dk : DifferentiableAt ℝ K (la q) :=
    (contDiffAt_fst.prodMk ((smoothκ dκ).comp _ contDiffAt_snd)).differentiableAt (by simp)
  have dl := (productLabel_smooth P.spatial P.atlas pq.1.1.1).mdifferentiableAt (by simp)
  have same : K ∘ (la : ℝ × S → ST₃) =ᶠ[𝓝 q] (lb : ℝ × S → ST₃) := by
    filter_upwards [(P.normalDomain A).isOpen.mem_nhds pq] with y hy
    exact chartEq hy.2.1
  have jet (v : TangentSpace I₄ q) : fderiv ℝ K (la q) (mvfderiv I₄ la q v) = mvfderiv I₄ lb q v := by
    have e : mvfderiv I₄ (K ∘ (la : ℝ × S → ST₃)) q v = mvfderiv I₄ lb q v := by
      unfold mvfderiv
      rw [same.mfderiv_eq (I := I₄) (I' := J₄)]
      rfl
    rw [mvfderiv_comp q dk.mdifferentiableAt dl,ContinuousLinearMap.comp_apply,mvfderiv_eq_fderiv] at e
    exact e
  ext v w
  have atq := eq (mvfderiv I₄ la q v) (mvfderiv I₄ la q w)
  change B.pairing (K (la q)) (fderiv ℝ K (la q) (mvfderiv I₄ la q v))
    (fderiv ℝ K (la q) (mvfderiv I₄ la q w)) = _ at atq
  rw [chartEq psrc,jet v,jet w] at atq
  exact (P.normalForm_in_label A pq.1 v w).trans (atq.symm.trans (Q.normalForm_in_label B qq.1 v w).symm)

/-- All local solved metrics admit one common representative on a genuine
open neighborhood of the complete initial section. At every point of this
neighborhood the representative is the germ of an actual solved metric. -/
theorem SmoothVacuumData.glue_normal_tensors [T2Space S] [SecondCountableTopology S]
    (data : SmoothVacuumData h k) :
    ∃ (P : ∀ s, LocalDevelopment h k s)
      (A : ∀ s, CoordinateGeodesicChart (P s).metric (P s).ambientChart ((P s).spatial s))
      (N : TopologicalSpace.Opens (ℝ × S)) (g : ℝ × S → B₄),
      (∀ s, ((0:ℝ),s) ∈ N) ∧
      (∀ q ∈ N, ∃ s, q ∈ (P s).normalDomain (A s) ∧ g =ᶠ[𝓝 q] (P s).normalCoefficients (A s)) ∧
      ∀ s p, ((0:ℝ),s) ∈ (P p).normalDomain (A p) → g =ᶠ[𝓝 ((0:ℝ),s)] (P p).normalCoefficients (A p) := by
  classical
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace Vec3 S
  let P : ∀ s, LocalDevelopment h k s := fun s => (data.local_development s).some
  have ex (s : S) : Nonempty (CoordinateGeodesicChart (P s).metric (P s).ambientChart ((P s).spatial s)) := by
    apply coordinate_time_exponential_chart _ _ (P s).ambient_atlas
    let x : (P s).U := ⟨initialSlice ((P s).spatial s),(P s).contains⟩
    exact (P s).ambientChart.map_source (mem_chart_source Vec4 x)
  let A := fun s => (ex s).some
  let Z : Set (ℝ × S) := Prod.fst ⁻¹' ({0} : Set ℝ)
  have closed : IsClosed Z := isClosed_singleton.preimage continuous_fst
  have cover : Z ⊆ ⋃ s, ((P s).normalDomain (A s) : Set (ℝ × S)) := by
    rintro ⟨t,s⟩ qt
    have t0 : t = 0 := qt
    subst t
    exact mem_iUnion.mpr ⟨s,(P s).center_in_normalDomain (A s)⟩
  obtain ⟨N,g,oN,zN,real,all⟩ := NeighborhoodGluing.glue_near_closed closed
    (fun s => ((P s).normalDomain (A s) : Set (ℝ × S))) (fun s => ((P s).normalDomain (A s)).isOpen)
    cover (fun s => ((P s).normalCoefficients (A s) : ℝ × S → B₄)) (by
      rintro ⟨t,s⟩ qt i hi j hj
      have t0 : t = 0 := qt
      subst t
      exact (P i).normal_germs_agree (P j) data (A i) (A j) s hi hj)
  exact ⟨P,A,⟨N,oN⟩,g,fun s => zN (show ((0:ℝ),s) ∈ Z from rfl),real,
    fun s => all ((0:ℝ),s) (show ((0:ℝ),s) ∈ Z from rfl)⟩

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
