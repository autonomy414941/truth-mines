module
public import TruthMines.Results.WilsonAdjointEdge.Level
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Sampling by an averaged grid shift; unit cells and their translates. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

theorem base_add (x : X) (z : Grid) : base (x+point z) = base x + z := by
  ext i
  simp [base, point]

theorem point_zero : point 0 = 0 := by ext; simp [point]

theorem point_add (z w : Grid) : point (z+w) = point z + point w := by
  ext i
  simp [point]

theorem point_step (i : Fin 4) : point (step i) = basis i := by
  ext j
  by_cases h : j = i
  · subst j; simp [point,step,basis,EuclideanSpace.single]
  · simp [point,step,basis,EuclideanSpace.single,h]

theorem point_diff (x : X) : dist x (point (base x)) ≤ 2 := by
  apply dist_point
  intro i
  rw [abs_of_nonneg (base_bounds x i).1]
  exact (base_bounds x i).2.le

theorem cell_zero_norm {x : X} (h : x ∈ cell 0) : ‖x‖ ≤ 2 := by
  have hh := point_diff x
  rwa [show base x = 0 from h, point_zero, dist_zero_right] at hh

theorem cell_zero_pos : 0 < volume (cell 0) := by rw [cell_vol]; exact zero_lt_one

theorem cell_distinct {z w : Grid} (h : z ≠ w) : Disjoint (cell z) (cell w) :=
  Set.disjoint_left.mpr fun x hx hy =>
    h ((show base x = z from hx).symm.trans (show base x = w from hy))

theorem union_cells (s : Finset Grid) :
    volume (⋃ z ∈ s, cell z) = s.card := by
  rw [measure_biUnion_finset (fun _ _ _ _ h => cell_distinct h) (fun z _ => cell_meas z)]
  simp [cell_vol]

theorem shift_iff (x : X) (z : Grid) : x + point z ∈ cell z ↔ x ∈ cell 0 := by
  simp [cell, base_add]

theorem cell_shift (f : X → ℝ) (z : Grid) :
    (∫ x in cell 0, f (x + point z)) = ∫ x in cell z, f x := by
  have he : (fun x => x + point z) ⁻¹' cell z = cell 0 :=
    Set.ext fun x => shift_iff x z
  have hm : MeasurableEmbedding (fun x => x + point z) :=
    (Homeomorph.addRight (point z)).measurableEmbedding
  have h := (measurePreserving_add_right volume (point z)).setIntegral_preimage_emb hm f (cell z)
  rw [he] at h
  exact h

theorem cell_int {f : X → ℝ} (hf : Continuous f) : IntegrableOn f (cell 0) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:X) 2)).mono_set fun _ hx =>
    mem_closedBall.mpr (by rw [dist_zero_right]; exact cell_zero_norm hx)

theorem shift_sum {f : X → ℝ} (hf : Continuous f) (hi : Integrable f) (s : Finset Grid) :
    (∫ x in cell 0, ∑ z ∈ s, f (x + point z)) =
      ∫ x in ⋃ z ∈ s, cell z, f x := by
  have hc (z : Grid) : IntegrableOn (fun x => f (x + point z)) (cell 0) :=
    cell_int (hf.comp (continuous_id.add continuous_const))
  rw [integral_finsetSum s (fun z _ => hc z),
    integral_biUnion_finset s (fun i _ => cell_meas i)
      (fun _ _ _ _ h => cell_distinct h) (fun _ _ => hi.integrableOn)]
  exact Finset.sum_congr rfl fun z _ => cell_shift f z

def draw (f : X → ℝ) (x : X) (z : Grid) := |f (x+point z)|

theorem shifted_mass {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (s : Finset Grid) (ht : ∀ x ∈ cell 0, Outside s (draw f x)) :
    (∫ x in cell 0, sizeSq s (draw f x)) = sqMass f := by
  simp only [sizeSq, draw, sq_abs]
  rw [shift_sum (f := fun x => f x^2) (hf.pow 2) (sq_int hf hs)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  let z := base x
  have hz : z ∉ s := fun h => hx (mem_iUnion₂.mpr ⟨z,h,rfl⟩)
  have h0 : x - point z ∈ cell 0 := (shift_iff _ z).mp (by rw [sub_add_cancel]; exact rfl)
  have hv := ht _ h0 _ hz
  simpa [draw, sq_eq_zero_iff] using hv

theorem diff_int {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (i : Fin 4) : Integrable (fun x => (f (x + basis i) - f x)^2) :=
  sq_int (f := fun x => f (x+basis i)-f x)
    ((hf.comp (continuous_id.add continuous_const)).sub hf)
    ((hs.comp_homeomorph (Homeomorph.addRight (basis i))).sub hs)

theorem step_mass_le {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (i : Fin 4) :
    (∫ x, (f (x + basis i) - f x)^2) ≤ ∫ x, (fderiv ℝ f x (basis i))^2 := by
  have hp : 0 ≤ ∫ x, (fderiv ℝ f x (basis i))^2 := integral_nonneg fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff hp, ofReal_integral_eq_lintegral_ofReal
    (diff_int hf.continuous hs i) (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (partial_int hf hs i) (Eventually.of_forall
      fun _ => sq_nonneg _)]
  simpa [quotient] using directional_bound hf (show 0 < (1:ℝ) by norm_num) (basis i)

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
