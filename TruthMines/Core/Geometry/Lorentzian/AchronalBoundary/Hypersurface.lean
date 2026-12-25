module

public import TruthMines.Core.Geometry.Lorentzian.AchronalBoundary.AxisCoordinates
public import TruthMines.Core.Geometry.Lorentzian.AchronalBoundary.GraphBox
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Every achronal boundary is a locally Lipschitz topological hypersurface

The graph box is obtained from the original Lorentzian metric and a
genuine smooth atlas chart at each boundary point. Its transverse coordinate
space has codimension one, the graph is the whole frontier in an open
ambient neighborhood, and the horizontal ball is homeomorphic to that
frontier portion. This establishes the smooth-spacetime case of Minguzzi,
*Lorentzian causality theory* (2019), Theorem 2.87(iii), together with the
no-edge property of Proposition 2.136 (in FutureSets).
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff NNReal
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
open CausalRelations

/-- A genuine local chart witnessing the locally Lipschitz hypersurface
property of an actual subset, including codimension one and the whole
boundary portion, not only an embedded graph contained in it. -/
structure LipschitzHypersurfaceChart (S : Set M) (p : M) where
  chart : OpenPartialHomeomorph M E
  atlas : chart ∈ IsManifold.maximalAtlas I₀ ∞ M
  point_source : p ∈ chart.source
  axis : E
  transverse : E →L[ℝ] ℝ
  normalized : transverse axis = 1
  codimension : Module.finrank ℝ transverse.ker+1 = Module.finrank ℝ E
  height : ℝ
  radius : ℝ
  height_pos : 0 < height
  radius_pos : 0 < radius
  graph : transverse.ker → ℝ
  slope : NNReal
  graph_zero : graph 0 = 0
  graph_lipschitz : LipschitzOnWith slope graph (Metric.ball (0:transverse.ker) radius)
  graph_range : ∀ w ∈ Metric.ball (0:transverse.ker) radius, graph w ∈ Ioo (-height) height
  box_source : Icc (-height) height ×ˢ Metric.ball (0:transverse.ker) radius ⊆
    (axisParametrization chart (chart p) axis transverse normalized).source
  ambient_open : IsOpen ((axisParametrization chart (chart p) axis transverse normalized) ''
      (Ioo (-height) height ×ˢ Metric.ball (0:transverse.ker) radius))
  ambient_point : p ∈ (axisParametrization chart (chart p) axis transverse normalized) ''
      (Ioo (-height) height ×ˢ Metric.ball (0:transverse.ker) radius)
  entire_graph : (fun w => axisParametrization chart (chart p) axis transverse normalized (graph w,w)) ''
      Metric.ball (0:transverse.ker) radius =
    S ∩ (axisParametrization chart (chart p) axis transverse normalized) ''
      (Ioo (-height) height ×ˢ Metric.ball (0:transverse.ker) radius)
  hypersurface_homeomorph : (Metric.ball (0:transverse.ker) radius) ≃ₜ
    (S ∩ (axisParametrization chart (chart p) axis transverse normalized) ''
      (Ioo (-height) height ×ˢ Metric.ball (0:transverse.ker) radius) : Set M)
  homeomorph_map : ∀ w : Metric.ball (0:transverse.ker) radius,
    (hypersurface_homeomorph w : M) =
      axisParametrization chart (chart p) axis transverse normalized (graph w,w)

namespace TimeOrientation

/-- The frontier of *every* future set, including a nonopen one, is locally
a genuine Lipschitz topological hypersurface in arbitrary finite dimension. -/
theorem IsFutureSet.lipschitz_boundary {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (hF : T.IsFutureSet F) {p : M} (hp : p ∈ frontier F) :
    Nonempty (LipschitzHypersurfaceChart (E := E) (frontier F) p) := by
  let e := chartAt E p
  have he : e ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have ps : p ∈ e.source := mem_chart_source E p
  let y : E := e p
  have yt : y ∈ e.target := e.map_source ps
  obtain ⟨C⟩ := exists_futureChartControl T e he yt
  let u := C.axis
  have unz : u ≠ 0 := by
    intro eq
    have ht := (C.axis_future y (Metric.mem_ball_self C.radius_pos)).1
    change G.form (e.symm y) (mfderiv I₀ I₀ e.symm y u) (mfderiv I₀ I₀ e.symm y u) < 0 at ht
    simp [eq] at ht
  obtain ⟨l,hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) unz
  have lnz : l.toLinearMap ≠ 0 := by
    intro heq
    have heq' := congrArg (fun f : E →ₗ[ℝ] ℝ => f u) heq
    change l u = 0 at heq'
    rw [hl] at heq'
    exact one_ne_zero heq'
  have kr : Module.finrank ℝ l.ker+1 = Module.finrank ℝ E :=
    Module.Dual.finrank_ker_add_one_of_ne_zero lnz
  obtain ⟨ρ,ρp,sub,steep⟩ := C.exists_steep_chord
  let h : ℝ := ρ/(4*(‖u‖+1))
  have hp' : 0 < h := div_pos ρp (by positivity)
  let r : ℝ := min (ρ/4) (ρ*h/2)
  have rp : 0 < r := lt_min (by positivity) (by positivity)
  let φ := axisParametrization e y u l hl
  have hnorm : h*‖u‖ ≤ ρ/4 := by
    have den : 0 < ‖u‖+1 := by positivity
    calc
      h*‖u‖ ≤ h*(‖u‖+1) := mul_le_mul_of_nonneg_left (by linarith) hp'.le
      _ = ρ/4 := by dsimp [h]; field_simp
  have box (t : ℝ) (ht : t ∈ Icc (-h) h) (w : l.ker)
      (hw : w ∈ Metric.ball (0:l.ker) r) :
      y+(t • u+(w:E)) ∈ Metric.ball y ρ := by
    have ht' : |t| ≤ h := abs_le.mpr ht
    have ht'' : ‖t • u‖ ≤ ρ/4 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans hnorm
    have hw' : ‖(w:E)‖ < ρ/4 := by
      have hw'' : ‖w‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
      exact hw''.trans_le (min_le_left _ _)
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have source : Icc (-h) h ×ˢ Metric.ball (0:l.ker) r ⊆ φ.source := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    exact (axisParametrization_mem_source e y u l hl (t,w)).2 (sub (box t ht w hw))
  have center : φ (0,0) = p := by
    rw [axisParametrization_apply]
    simpa [y] using e.left_inv ps
  have relation (a : ℝ) (ha : a ∈ Icc (-h) h) (b : ℝ) (hb : b ∈ Icc (-h) h)
      (x : l.ker) (hx : x ∈ Metric.ball (0:l.ker) r)
      (z : l.ker) (hz : z ∈ Metric.ball (0:l.ker) r) (ab : a < b)
      (cone : ‖z-x‖ < ρ*(b-a)) : T.Chronological (φ (a,x)) (φ (b,z)) := by
    let A : E := y+(a • u+(x:E))
    let B : E := y+(b • u+(z:E))
    have diff : B-A-(b-a) • C.axis = (z:E)-(x:E) := by
      change (y+(b • u+(z:E)))-(y+(a • u+(x:E)))-(b-a) • u = (z:E)-(x:E)
      rw [sub_smul]
      abel
    have cond : ‖B-A-(b-a) • C.axis‖ < (b-a)*ρ := by
      rw [diff,mul_comm (b-a) ρ]
      exact cone
    have h' := steep A (box a ha x hx) B (box b hb z hz) (b-a) (sub_pos.mpr ab) cond
    exact h'.chronological
  have cone_w (w : l.ker) (hw : w ∈ Metric.ball (0:l.ker) r) : ‖w‖ < ρ*h := by
    have wn : ‖w‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    exact wn.trans_le ((min_le_right _ _).trans (by linarith [mul_pos ρp hp']))
  have ht0 : (0:ℝ) ∈ Icc (-h) h := ⟨by linarith,hp'.le⟩
  have w0 : (0:l.ker) ∈ Metric.ball (0:l.ker) r := Metric.mem_ball_self rp
  have lower (w : l.ker) (hw : w ∈ Metric.ball (0:l.ker) r) : φ (-h,w) ∉ closure F := by
    apply hF.past_of_frontier hp
    rw [←center]
    exact relation (-h) ⟨le_rfl,by linarith⟩ 0 ht0 w hw 0 w0 (by linarith)
      (by simpa using cone_w w hw)
  have upper (w : l.ker) (hw : w ∈ Metric.ball (0:l.ker) r) : φ (h,w) ∈ interior F := by
    apply hF.future_of_closure hp.1
    rw [←center]
    exact relation 0 ht0 h ⟨by linarith,le_rfl⟩ 0 w0 w hw hp'
      (by simpa using cone_w w hw)
  obtain ⟨f,K,f0,lip,range,op,mem,graph,⟨homeo,homeo_map⟩⟩ := boundary_graph_in_box hF φ hp' rp ρp
    source (center.symm ▸ hp) lower upper relation
  refine ⟨⟨e,he,ps,u,l,hl,kr,h,r,hp',rp,f,K,f0,lip,range,source,
    op,?_,graph,homeo,homeo_map⟩⟩
  change p ∈ φ '' (Ioo (-h) h ×ˢ Metric.ball (0:l.ker) r)
  exact (congrArg (fun z : M => z ∈ φ '' (Ioo (-h) h ×ˢ Metric.ball (0:l.ker) r)) center).mp mem

/-- The frontier of every past set is likewise a locally Lipschitz
topological hypersurface. -/
theorem IsPastSet.lipschitz_boundary {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (hF : T.IsPastSet F) {p : M} (hp : p ∈ frontier F) :
    Nonempty (LipschitzHypersurfaceChart (E := E) (frontier F) p) := by
  simpa only [frontier_compl] using hF.compl.lipschitz_boundary
    (by simpa only [frontier_compl] using hp)

/-- In particular, the boundary of the chronological future of every
arbitrary subset is a closed achronal locally Lipschitz hypersurface
whenever nonempty. -/
theorem chronologicalFuture_lipschitz_boundary {G : LorentzianMetric I₀ M}
    (T : TimeOrientation G) (A : Set M) {p : M}
    (hp : p ∈ frontier (T.chronologicalFuture A)) :
    Nonempty (LipschitzHypersurfaceChart (E := E) (frontier (T.chronologicalFuture A)) p) :=
  (T.isFutureSet_chronologicalFuture A).lipschitz_boundary hp

/-- The same theorem for chronological pasts of arbitrary subsets. -/
theorem chronologicalPast_lipschitz_boundary {G : LorentzianMetric I₀ M}
    (T : TimeOrientation G) (A : Set M) {p : M}
    (hp : p ∈ frontier (T.chronologicalPast A)) :
    Nonempty (LipschitzHypersurfaceChart (E := E) (frontier (T.chronologicalPast A)) p) :=
  (T.isPastSet_chronologicalPast A).lipschitz_boundary hp

end TimeOrientation
end TruthMines.Core.Geometry.Lorentzian
