module

public import TruthMines.Results.SphericalPoints.RealRegion
public import TruthMines.Results.SphericalPoints.Primitive
public import TruthMines.Results.SphericalPoints.PeriodSize

/-!
# Summing the primitive estimates over admissible classes
-/

@[expose] public section

open Finset
open TruthMines.Core.NumberTheory.Campana (density_pos)
open scoped Classical

noncomputable section

namespace SphericalPoints.Small

variable {s : Signature} {e : Equation} (f : Small s e) {X : ℝ}

lemma card_sum (hX : 0 < X) :
    (#(f.points X):ℝ) = ∑ z ∈ f.val.classes, (#(f.domain.primitive z X):ℝ) := by
  have hm : Set.MapsTo f.val.residue (↑(f.points X)) (↑f.val.classes) :=
    fun u hu => f.val.mem_classes.mpr ((f.point_iff hX).mp hu).2.1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine sum_congr rfl fun z hz => ?_
  have he : (f.points X).filter (fun u => f.val.residue u = z) =
      f.domain.primitive z X := by
    ext u
    rw [mem_filter,f.point_iff hX,Region.primitive,mem_filter,f.domain.mem_cell hX]
    exact ⟨fun h => ⟨⟨h.2,h.1.2.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,(show f.val.residue u = z from h.1.1).symm ▸
        (f.val.mem_classes.mp hz),h.1.2⟩,h.1.1⟩⟩
  rw [he]

def main := #f.val.classes * f.domain.coefficient f.val.period

lemma main_nonneg : 0 ≤ f.main := by
  have := density_pos f.val.period
  have := f.domain.area_nonneg
  unfold main Region.coefficient
  positivity

lemma main_pos (hX : 0 < X) (h : (f.points X).Nonempty) : 0 < f.main := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨_,hz,ht⟩ := (f.point_iff hX).mp hu
  have hc := card_pos.mpr (show f.val.classes.Nonempty from
    ⟨f.val.residue u,f.val.mem_classes.mpr hz⟩)
  have := f.area_pos ht
  have := density_pos f.val.period
  have := f.val.period_pos
  unfold main Region.coefficient
  positivity

theorem estimate (hX : 0 < X) :
    |(#(f.points X):ℝ) - f.main * X^2| ≤
      (periodBound s e)^2 * f.domain.discrepancy * X^(3/2:ℝ) := by
  rw [f.card_sum hX,main,mul_assoc,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (sum_le_sum fun z hz => f.domain.primitive_error z hX
    (f.val.mem_classes.mp hz).coprime)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right f.classes_le f.domain.discrepancy_nonneg) (by positivity)

end SphericalPoints.Small
