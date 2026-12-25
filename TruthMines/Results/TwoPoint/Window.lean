module

public import TruthMines.Results.TwoPoint.Pencil
public import TruthMines.Results.TwoPoint.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Counting rays inside a fixed window -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

def view (C : Curve) (a b : Plane) (t : ℝ) :=
  dot a (C.point t) / (dot b (C.point t) + 1)

def viewD (C : Curve) (a b : Plane) (t : ℝ) :=
  (dot a (C.vel t) * (dot b (C.point t) + 1) - dot a (C.point t) * dot b (C.vel t)) /
    (dot b (C.point t) + 1)^2

def window (C : Curve) (a b : Plane) :=
  {t | dot b (C.point t) + 1 ≠ 0 ∧ C.view a b t ∈ Ioo (-1) 1}

def count (C : Curve) (a b : Plane) := weight (C.window a b) (C.viewD a b)

theorem measurable_window (C : Curve) (a b : Plane) : MeasurableSet (C.window a b) := by
  have hm : Measurable fun t => dot b (C.point t) + 1 := by unfold dot proj; fun_prop
  have hn : Measurable (C.view a b) := by unfold view dot proj; fun_prop
  exact (measurableSet_eq_fun hm measurable_const).compl.inter (hn measurableSet_Ioo)

theorem measurable_count (C : Curve) (a b : Plane) : Measurable (C.count a b) := by
  apply measurable_weight (C.measurable_window a b)
  unfold viewD dot proj
  fun_prop

theorem diff_dot (C : Curve) {t : ℝ} (ht : t ∈ C.E) (a : Plane) :
    HasDerivAt (fun t => dot a (C.point t)) (dot a (C.vel t)) t :=
  ((C.diffx _ ht).const_mul a.1).add ((C.diffy _ ht).const_mul a.2)

theorem Embedded.one_sheet (h : C.Embedded S) (hs : Sparse S) {a b : Plane}
    (hb : Based S a b) : (∫⁻ t in C.E, C.count a b t) ≤ 2 := by
  obtain ⟨hn,p,hp,h₁,h₂⟩ := hb
  have hi : InjOn (C.view a b) (C.window a b ∩ C.E) := by
    have hind (s : ℝ) : a.1 - s*b.1 ≠ 0 ∨ a.2 - s*b.2 ≠ 0 := by
      by_contra! h₀
      have hh : dot a p = s * dot b p := by
        unfold dot proj
        rw [sub_eq_zero.mp h₀.1, sub_eq_zero.mp h₀.2]
        ring
      rw [show dot b p = -1 by linarith] at hh
      have he : s = 0 := by linarith
      rw [he, zero_mul, zero_mul, sub_zero, sub_zero] at h₀
      exact hn (Prod.ext h₀.1 h₀.2)
    have he := h.pencil_inj hs hp a.1 a.2 0 b.1 b.2 1 (by rwa [add_zero]) h₂ hind
      (A := C.window a b ∩ C.E) (fun _ ht => ⟨ht.2, ht.1.1⟩)
    simp only [add_zero] at he
    exact he
  have hd : ∀ t ∈ C.window a b ∩ C.E, HasDerivAt (C.view a b) (C.viewD a b t) t :=
    fun _ ht => (C.diff_dot ht.2 a).div ((C.diff_dot ht.2 b).add_const 1) ht.1.1
  unfold count weight
  rw [setLIntegral_indicator (C.measurable_window a b),
    area_eq ((C.measurable_window a b).inter C.mE) hd hi]
  refine (measure_mono (show C.view a b '' (C.window a b ∩ C.E) ⊆ Ioo (-1) 1 from
    image_subset_iff.mpr fun _ ht => ht.1.2)).trans ?_
  rw [Real.volume_Ioo]
  norm_num

end Curve

end TruthMines.Results.TwoPoint
