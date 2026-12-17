module

public import TruthMines.TwoPoint.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Real projections and bounds from coverings by intervals -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

def level (m : ℝ) (p : Plane) := p.2 - m*p.1

def graph (m : ℝ) (f : ℝ → ℝ) (b : ℝ) : Plane := (f b, b + m*f b)

@[simp] theorem level_graph (m : ℝ) (f : ℝ → ℝ) (b : ℝ) : level m (graph m f b) = b := by
  simp [level, graph]

theorem graph_inj (m : ℝ) (f : ℝ → ℝ) : Function.Injective (graph m f) :=
  Function.LeftInverse.injective (g := level m) (level_graph m f)

@[fun_prop] theorem continuous_level (m : ℝ) : Continuous (level m) := by
  unfold level; fun_prop

theorem level_lipschitz (m : ℝ) (hm : |m| ≤ 1) : LipschitzWith 2 (level m) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, level, level,
    show p.2-m*p.1-(q.2-m*q.1) = (p.2-q.2)-m*(p.1-q.1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_right hm (abs_nonneg (p.1-q.1))
  norm_num
  linarith [le_max_left |p.1-q.1| |p.2-q.2|, le_max_right |p.1-q.1| |p.2-q.2|]

abbrev length : Measure Plane := μH[1]

theorem image_le (hm : |m| ≤ 1) (E : Set Plane) : volume (level m '' E) ≤ 2 * length E := by
  simpa [length] using (level_lipschitz m hm).hausdorffMeasure_image_le zero_le_one E

theorem image_le_restrict (hm : |m| ≤ 1) (he : MeasurableSet E)
    {A : Set Plane} (ha : A ⊆ E) : volume (level m '' A) ≤ 2 * length.restrict E A := by
  rw [Measure.restrict_apply' he, inter_eq_left.mpr ha]
  exact image_le hm A

/-- A common disjoint-interval argument, first used on slopes and then on levels. -/
theorem interval_bound {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    (A : Set α) (F : α → ℝ) (D : Set ι) (c R : ι → ℝ)
    {M : ℝ≥0∞} {B : ℝ} {U : Set ℝ}
    (hr : ∀ i ∈ D, 0 < R i ∧ R i ≤ B ∧ ball (c i) (R i) ⊆ U)
    (hc : ∀ x ∈ A, ∃ i ∈ D, F x = c i)
    (hh : ∀ i ∈ D, ν (A ∩ F ⁻¹' ball (c i) (4 * R i)) ≤ M * volume (ball (c i) (R i))) :
    ν A ≤ M * volume U := by
  obtain ⟨T,ht,hd,hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball D c R B
      (fun i hi => (hr i hi).2.1) 4 (by norm_num)
  have ht' := hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun i hi => ⟨c i, mem_ball_self (hr i (ht hi)).1⟩)
  have hsub : A ⊆ ⋃ j ∈ T, A ∩ F ⁻¹' ball (c j) (4 * R j) := by
    intro x hx
    obtain ⟨i,hi,he⟩ := hc x hx
    obtain ⟨j,hj,hij⟩ := hcover i hi
    refine mem_biUnion hj ⟨hx, hij ?_⟩
    rw [he]
    exact mem_ball_self (hr i hi).1
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_biUnion_le ν ht' (fun j => A ∩ F ⁻¹' ball (c j) (4 * R j))
    _ ≤ ∑' j : T, M * volume (ball (c j) (R j)) :=
      ENNReal.tsum_le_tsum fun j => hh j (ht j.property)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← measure_biUnion ht' hd (fun _ _ => isOpen_ball.measurableSet)]
      exact mul_le_mul_right (measure_mono (iUnion₂_subset fun j hj => (hr j (ht hj)).2.2)) _

end Projection

end TruthMines.TwoPoint
