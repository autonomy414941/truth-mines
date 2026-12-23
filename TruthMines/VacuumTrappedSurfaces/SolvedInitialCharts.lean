module

public import TruthMines.VacuumTrappedSurfaces.ProductTimeField
public import TruthMines.VacuumTrappedSurfaces.IsometricChartFrames
public import TruthMines.VacuumTrappedSurfaces.WholeVacuumNeighborhood

/-!
# The true initial jet in an arbitrary solved chart of the glued metric

The vertical field is the actual time velocity. Each solved spacetime chart
sends the entire local zero section to the ordinary initialized plane and
sends this field there to the normalized time axis. This is a statement
about the derivative of the actual local diffeomorphism.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.VacuumTrappedSurfaces.NormalDevelopment
open TruthMines.VacuumTrappedSurfaces.ProductSpacetime
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "ST₃" => ℝ × Vec3
local notation "J₄" => 𝓘(ℝ,ST₃)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ} {p : S}

theorem productLabel_time_vector (u : OpenPartialHomeomorph S Vec3)
    (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S) {q : ℝ × S} (hq : q ∈ (productLabel u).source) :
    mfderiv I₄ J₄ (productLabel u : ℝ × S → ST₃) q (timeVector q) = ((1:ℝ),0) := by
  obtain ⟨t,s⟩ := q
  have sm := (productLabel_smooth u hu hq).mdifferentiableAt (by simp)
  have st := (timeLine_smooth s t).mdifferentiableAt (by simp)
  have chain := mvfderiv_comp_apply (g := (productLabel u : ℝ × S → ST₃)) (f := timeLine s) t sm st
    (show TangentSpace 𝓘(ℝ,ℝ) t from (1:ℝ))
  rw [mvfderiv_eq_fderiv] at chain
  change fderiv ℝ (fun r : ℝ => (r,u s)) t 1 = _ at chain
  rw [(hasFDerivAt_prodMk_left t (u s)).fderiv] at chain
  exact chain.symm

theorem CoordinateGeodesicChart.initial_time_derivative {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold I₄ ∞ M] {G : LorentzianMetric I₄ M} {c : OpenPartialHomeomorph M Vec4} {p : Vec3}
    (A : CoordinateGeodesicChart G c p) {y : Vec3} (hy : ((0:ℝ),y) ∈ A.chart.source) :
    fderiv ℝ (A.chart : ST₃ → Vec4) ((0:ℝ),y) ((1:ℝ),0) = basisVec4 0 := by
  have velocity := (ContinuousLinearMap.fst ℝ Vec4 Vec4).hasFDerivAt.comp_hasDerivAt 0 (A.geodesic (0,y) hy)
  let l := fun t : ℝ => (t,y)
  have da : HasFDerivAt (A.chart : ST₃ → Vec4) (fderiv ℝ (A.chart : ST₃ → Vec4) (l 0)) (l 0) :=
    ((A.smooth.contDiffAt (A.chart.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have dl : HasFDerivAt l (ContinuousLinearMap.inl ℝ ℝ Vec3) (0:ℝ) := hasFDerivAt_prodMk_left (0:ℝ) y
  have jet := da.comp (0:ℝ) dl
  have v : HasDerivAt (fun t : ℝ => A.chart (t,y)) (A.velocity (0,y)) 0 := velocity
  exact (show fderiv ℝ (A.chart : ST₃ → Vec4) (0,y) (1,0) = A.velocity (0,y) from
    jet.hasDerivAt.unique v).trans (A.initial y hy).2

def LocalDevelopment.solvedMap (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {U : TopologicalSpace.Opens (ℝ × S)}
    (ne : Nonempty U) (W : Set U) (op : IsOpen W) : OpenPartialHomeomorph U P.U :=
  ((P.normalMap A).subtypeRestr ne).restrOpen W op

theorem LocalDevelopment.solved_original_source (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {U : TopologicalSpace.Opens (ℝ × S)}
    {ne : Nonempty U} {W : Set U} {op : IsOpen W} {x : U} (hx : x ∈ (P.solvedMap A ne W op).source) :
    x.val ∈ (P.normalMap A).source := by
  simpa only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx.1

theorem LocalDevelopment.solved_chart_action (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {U : TopologicalSpace.Opens (ℝ × S)}
    {ne : Nonempty U} {W : Set U} {op : IsOpen W} {x : U} (hx : x ∈ (P.solvedMap A ne W op).source) :
    P.ambientChart (P.solvedMap A ne W op x) = A.chart (productLabel P.spatial x.val) :=
  P.ambientChart.right_inv (P.solved_original_source A hx).2

theorem LocalDevelopment.solved_initial_jet (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {U : TopologicalSpace.Opens (ℝ × S)}
    (full : ∀ s : S, ((0:ℝ),s) ∈ U) {ne : Nonempty U} {W : Set U} {op : IsOpen W} (s : S)
    (hx : (⟨((0:ℝ),s),full s⟩ : U) ∈ (P.solvedMap A ne W op).source) :
    let q : U := ⟨((0:ℝ),s),full s⟩
    let a := (P.solvedMap A ne W op).trans P.ambientChart
    a q = initialSlice (P.spatial s) ∧ mvfderiv I₄ a q (timeVectorOn U q) = basisVec4 0 := by
  let q : U := ⟨((0:ℝ),s),full s⟩
  let e := P.solvedMap A ne W op
  let a := e.trans P.ambientChart
  let la := productLabel P.spatial
  let inc := (Subtype.val : U → ℝ × S)
  have src := P.solved_original_source A hx
  refine ⟨(P.solved_chart_action A hx).trans (A.initial (P.spatial s) src.1.2).1,?_⟩
  have rep : (a : U → Vec4) =ᶠ[𝓝 q] (((A.chart : ST₃ → Vec4) ∘ (la : ℝ × S → ST₃)) ∘ inc) := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact P.solved_chart_action A hz
  have sm : MDifferentiableAt I₄ J₄ (la : ℝ × S → ST₃) q.val :=
    (productLabel_smooth P.spatial P.atlas src.1.1).mdifferentiableAt (by simp)
  have da : MDifferentiableAt J₄ I₄ (A.chart : ST₃ → Vec4) (la q.val) :=
    ((A.smooth.contDiffAt (A.chart.open_source.mem_nhds src.1.2)).differentiableAt (by simp)).mdifferentiableAt
  have di := (contMDiff_subtype_val (I := I₄) (U := U) (n := ∞)).contMDiffAt.mdifferentiableAt (x := q) (by simp)
  have coord : mvfderiv I₄ a q (timeVectorOn U q) =
      mvfderiv I₄ (((A.chart : ST₃ → Vec4) ∘ (la : ℝ × S → ST₃)) ∘ inc) q (timeVectorOn U q) := by
    unfold mvfderiv
    rw [rep.mfderiv_eq (I := I₄) (I' := I₄)]
    rfl
  rw [mvfderiv_comp_apply (f := inc) q (da.comp q.val sm) di,push_timeVectorOn,
    mvfderiv_comp_apply (f := (la : ℝ × S → ST₃)) q.val da sm,mvfderiv_eq_fderiv] at coord
  exact coord.trans (by
    rw [show mfderiv I₄ J₄ la q.val (timeVector q.val) = ((1:ℝ),0) from productLabel_time_vector P.spatial P.atlas src.1.1]
    exact CoordinateGeodesicChart.initial_time_derivative A src.1.2)

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
