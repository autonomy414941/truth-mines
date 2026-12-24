module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.LocalCausal
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.LocalTimelike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global openness of chronology

Perturb a short first or last piece, then use unchanged finite
concatenations. Hence chronology is an open relation on the actual product
manifold, and every chronological future or past is open. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.TimeOrientation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

private theorem TimelikePiece.eventually_left {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q : M} (h : T.TimelikePiece p q) :
    ∀ᶠ p' in 𝓝 p, T.Chronological p' q := by
  obtain ⟨c,hc⟩ := h
  have start : c.start ∈ Icc c.start c.finish := ⟨le_rfl,c.ordered.le⟩
  obtain ⟨r,rp,loc⟩ := CausalRelations.local_timelike_endpoints c hc start
  let δ := min (r/2) ((c.finish-c.start)/2)
  have δp : 0 < δ := lt_min (by positivity) (by linarith [c.ordered])
  let b := c.start+δ
  have ab : c.start < b := by dsimp [b]; linarith
  have bf : b < c.finish := by
    have h : δ ≤ (c.finish-c.start)/2 := min_le_right _ _
    dsimp [b]; linarith [c.ordered]
  have br : b ∈ Metric.ball c.start r := by
    have h : δ ≤ r/2 := min_le_left _ _
    rw [Metric.mem_ball,Real.dist_eq]
    have eq : b-c.start = δ := by dsimp [b]; ring
    rw [eq,abs_of_pos δp]
    linarith
  have near := (loc c.start start b ⟨ab.le,bf.le⟩ (Metric.mem_ball_self rp) br ab).1
  have tail : T.TimelikePiece (c.curve b) (c.curve c.finish) :=
    ⟨c.restrict ab.le le_rfl bf,hc.restrict ab.le le_rfl bf⟩
  rw [c.start_eq] at near
  rw [c.finish_eq] at tail
  filter_upwards [near] with p' hp'
  exact hp'.chronological.trans tail.chronological

private theorem TimelikePiece.eventually_right {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q : M} (h : T.TimelikePiece p q) :
    ∀ᶠ q' in 𝓝 q, T.Chronological p q' := by
  obtain ⟨c,hc⟩ := h
  have finish : c.finish ∈ Icc c.start c.finish := ⟨c.ordered.le,le_rfl⟩
  obtain ⟨r,rp,loc⟩ := CausalRelations.local_timelike_endpoints c hc finish
  let δ := min (r/2) ((c.finish-c.start)/2)
  have δp : 0 < δ := lt_min (by positivity) (by linarith [c.ordered])
  let a := c.finish-δ
  have af : a < c.finish := by dsimp [a]; linarith
  have sa : c.start < a := by
    have h : δ ≤ (c.finish-c.start)/2 := min_le_right _ _
    dsimp [a]; linarith [c.ordered]
  have ar : a ∈ Metric.ball c.finish r := by
    have h : δ ≤ r/2 := min_le_left _ _
    rw [Metric.mem_ball,Real.dist_eq]
    have eq : a-c.finish = -δ := by dsimp [a]; ring
    rw [eq,abs_neg,abs_of_pos δp]
    linarith
  have near := (loc a ⟨sa.le,af.le⟩ c.finish finish ar (Metric.mem_ball_self rp) af).2
  have head : T.TimelikePiece (c.curve c.start) (c.curve a) :=
    ⟨c.restrict le_rfl af.le sa,hc.restrict le_rfl af.le sa⟩
  rw [c.finish_eq] at near
  rw [c.start_eq] at head
  filter_upwards [near] with q' hq'
  exact head.chronological.trans hq'.chronological

/-- Chronological precedence is robust under moving the initial point. -/
theorem Chronological.eventually_left {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q : M} (h : T.Chronological p q) :
    ∀ᶠ p' in 𝓝 p, T.Chronological p' q := by
  induction h with
  | single h => exact h.eventually_left
  | tail _ h ih =>
    filter_upwards [ih] with p' hp'
    exact hp'.trans h.chronological

/-- Chronological precedence is robust under moving the final point. -/
theorem Chronological.eventually_right {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q : M} (h : T.Chronological p q) :
    ∀ᶠ q' in 𝓝 q, T.Chronological p q' := by
  induction h with
  | single h => exact h.eventually_right
  | tail h k _ =>
    filter_upwards [k.eventually_right] with q' hq'
    exact h.trans hq'

/-- Standard global openness of the chronological relation on spacetime. -/
theorem isOpen_chronological {G : LorentzianMetric I₀ M} (T : TimeOrientation G) :
    IsOpen {w : M×M | T.Chronological w.1 w.2} := by
  apply isOpen_iff_mem_nhds.2
  rintro ⟨p,q⟩ hpq
  obtain ⟨z,hpz,hzq⟩ := hpq.exists_between
  exact mem_nhds_prod_iff.mpr ⟨{p' | T.Chronological p' z},hpz.eventually_left,
    {q' | T.Chronological z q'},hzq.eventually_right,
    fun _ h => h.1.trans h.2⟩

theorem isOpen_chronologicalFuture {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    IsOpen (T.chronologicalFuture A) := by
  apply isOpen_iff_mem_nhds.2
  rintro q ⟨p,hp,h⟩
  filter_upwards [h.eventually_right] with q' h'
  exact ⟨p,hp,h'⟩

theorem isOpen_chronologicalPast {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    IsOpen (T.chronologicalPast A) := by
  apply isOpen_iff_mem_nhds.2
  rintro p ⟨q,hq,h⟩
  filter_upwards [h.eventually_left] with p' h'
  exact ⟨q,hq,h'⟩

/-- Every point can be approximated by points strictly to its chronological
future and strictly to its chronological past. This follows from the same
true local timelike perturbation, applied to the stationary coordinate path. -/
theorem self_mem_closure_chronological {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (p : M) :
    p ∈ closure {q | T.Chronological p q} ∧ p ∈ closure {q | T.Chronological q p} := by
  let e := chartAt E p
  have he : e ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E p
  let y : E := e p
  obtain ⟨C⟩ := CausalRelations.exists_futureChartControl T e he (e.map_source hp)
  let x : ℝ → E := fun _ => y
  have h := C.approximate_endpoints (a := 0) (b := 1) (V := 0)
    (by norm_num) (by simp [C.sep_pos.le]) x
    (fun _ _ => contDiffAt_const)
    (fun _ _ => Metric.mem_ball_self (by linarith [C.radius_pos]))
    (by intro t ht; simp [x])
    (by intro t ht; simp [x,LorentzianMetric.FutureCausalAt])
  change e.symm (e p) ∈ closure {q | T.Chronological (e.symm (e p)) q} ∧
    e.symm (e p) ∈ closure {q | T.Chronological q (e.symm (e p))} at h
  rw [e.left_inv hp] at h
  exact h

end TruthMines.Core.Geometry.Lorentzian.TimeOrientation
