module

public import TruthMines.Results.TwoPoint.Pencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # The sum of horizontal and vertical variations as a locally finite measure -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

def speed (C : Curve) (t : ℝ) := |C.dx t| + |C.dy t|

def length (C : Curve) :=
  ((volume.restrict C.E).withDensity (fun t => ENNReal.ofReal (C.speed t))).map C.point

def localSpeed (C : Curve) (p : Plane) (r : ℝ) :=
  (C.point ⁻¹' ball p r).indicator (fun t => ENNReal.ofReal (C.speed t))

theorem speed_nonneg (C : Curve) (t : ℝ) : 0 ≤ C.speed t := add_nonneg (abs_nonneg _) (abs_nonneg _)

@[fun_prop] theorem measurable_speed (C : Curve) : Measurable C.speed := by
  exact (continuous_abs.measurable.comp C.mdx).add (continuous_abs.measurable.comp C.mdy)

@[fun_prop] theorem measurable_localSpeed (C : Curve) (p : Plane) (r : ℝ) :
    Measurable (C.localSpeed p r) :=
  C.measurable_speed.ennreal_ofReal.indicator (C.measurable_point isOpen_ball.measurableSet)

theorem length_apply (C : Curve) {A : Set Plane} (ha : MeasurableSet A) :
    C.length A = ∫⁻ t in (C.point ⁻¹' A) ∩ C.E, ENNReal.ofReal (C.speed t) := by
  rw [length, Measure.map_apply C.measurable_point ha,
    withDensity_apply _ (C.measurable_point ha), Measure.restrict_restrict (C.measurable_point ha)]

theorem localSpeed_integral (C : Curve) (p : Plane) (r : ℝ) :
    (∫⁻ t in C.E, C.localSpeed p r t) = C.length (ball p r) := by
  rw [C.length_apply isOpen_ball.measurableSet, localSpeed,
    setLIntegral_indicator (C.measurable_point isOpen_ball.measurableSet)]

theorem Embedded.compl_null (h : C.Embedded S) : C.length C.traceᶜ = 0 := by
  rw [C.length_apply h.measurable.compl]
  have he : C.point ⁻¹' C.traceᶜ ∩ C.E = ∅ :=
    eq_empty_of_forall_notMem fun t ht => ht.1 ⟨t, ht.2, rfl⟩
  rw [he]
  simp

theorem mem_box {q : Plane} : q ∈ ball p r ↔ |q.1 - p.1| < r ∧ |q.2 - p.2| < r := by
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]

theorem Embedded.length_le (h : C.Embedded S) (hs : Sparse S) (p : Plane) (r : ℝ) :
    C.length (ball p r) ≤ ENNReal.ofReal (8*r) := by
  let A := (C.point ⁻¹' ball p r) ∩ C.E
  have ha : MeasurableSet A := (C.measurable_point isOpen_ball.measurableSet).inter C.mE
  have hx : MapsTo C.x A (Icc (p.1-r) (p.1+r)) := by
    intro t ht
    have hh : |C.x t - p.1| < r := (mem_box.mp ht.1).1
    obtain ⟨le,ge⟩ := abs_lt.mp hh
    exact ⟨by linarith, by linarith⟩
  have hy : MapsTo C.y A (Icc (p.2-r) (p.2+r)) := by
    intro t ht
    have hh : |C.y t - p.2| < r := (mem_box.mp ht.1).2
    obtain ⟨le,ge⟩ := abs_lt.mp hh
    exact ⟨by linarith, by linarith⟩
  have h₁ := ((h.atMostTwo_x hs).subset inter_subset_right).area_le ha C.mx
    (D := C.dx) (fun t ht => C.diffx t ht.2) hx
  have h₂ := ((h.atMostTwo_y hs).subset inter_subset_right).area_le ha C.my
    (D := C.dy) (fun t ht => C.diffy t ht.2) hy
  rw [C.length_apply isOpen_ball.measurableSet]
  simp_rw [speed, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  rw [lintegral_add_left (show Measurable fun t => ENNReal.ofReal |C.dx t| from
    (continuous_abs.measurable.comp C.mdx).ennreal_ofReal)]
  refine (add_le_add h₁ h₂).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc, show p.1+r-(p.1-r) = 2*r by ring,
    show p.2+r-(p.2-r) = 2*r by ring, show 8*r = 2*(2*(2*r)) by ring,
    ← two_mul]
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, le_refl]

theorem Embedded.locallyFinite (h : C.Embedded S) (hs : Sparse S) :
    IsLocallyFiniteMeasure C.length :=
  ⟨fun p => ⟨ball p 1, ball_mem_nhds _ zero_lt_one,
    (h.length_le hs p 1).trans_lt ENNReal.ofReal_lt_top⟩⟩

end Curve

end TruthMines.Results.TwoPoint
