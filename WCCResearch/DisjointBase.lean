module
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic.Linarith

/-!
# A base with countably many disjoint levels

The space need not be separable. At a fixed rational radius discard the
closed union of all earlier balls in a well-ordering of the centers.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X : Type*} [MetricSpace X]

def piece (q : ℚ) (i : X) : Set X :=
  Metric.ball i (q : ℝ) \ closure (⋃ j ∈ {j : X | WellOrderingRel j i},
    Metric.ball j (q : ℝ))

theorem piece_open (q : ℚ) (i : X) : IsOpen (piece q i) :=
  Metric.isOpen_ball.sdiff isClosed_closure

theorem piece_unique {q : ℚ} {x i j : X} (hi : x ∈ piece q i) (hj : x ∈ piece q j) :
    i = j := by
  rcases trichotomous_of WellOrderingRel i j with h | h | h
  · exact (hj.2 (subset_closure (mem_iUnion₂.mpr ⟨i,h,hi.1⟩))).elim
  · exact h
  · exact (hi.2 (subset_closure (mem_iUnion₂.mpr ⟨j,h,hj.1⟩))).elim

theorem piece_basis {U : Set X} {x : X} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ (q : ℚ) (i : X), x ∈ piece q i ∧ piece q i ⊆ U := by
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let C := Metric.ball x (d / 2)
  have hC : C.Nonempty := ⟨x,Metric.mem_ball_self (half_pos hd)⟩
  have hw : WellFounded (WellOrderingRel : X → X → Prop) := IsWellOrder.wf
  let i := hw.min C hC
  have hix : dist i x < d / 2 := Metric.mem_ball.mp (hw.min_mem C hC)
  obtain ⟨q,hq,hqd⟩ := exists_rat_btwn hix
  refine ⟨q,i,⟨Metric.mem_ball.mpr (by rwa [dist_comm]),?_⟩,?_⟩
  · intro h
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp h (d / 2 - q) (sub_pos.mpr hqd)
    obtain ⟨j,hji,hyj⟩ := mem_iUnion₂.mp hy
    have hyj' := Metric.mem_ball.mp hyj
    have hjC : j ∈ C := Metric.mem_ball.mpr (by
      rw [dist_comm j x]
      linarith [dist_triangle x y j])
    exact (hw.not_lt_min C hjC) hji
  · intro y hy
    apply hsub
    have hyi : dist y i < (q : ℝ) := Metric.mem_ball.mp hy.1
    exact Metric.mem_ball.mpr (by linarith [dist_triangle y i x])

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
