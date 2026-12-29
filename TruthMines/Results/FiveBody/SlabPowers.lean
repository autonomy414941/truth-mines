module

public import TruthMines.Results.FiveBody.SlabBudget

/-!
# Power savings on the unit slab after charging the inward rate
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma angular_budget :
    slabRate F w l * (angularShell F r D w l (F*r^19)).Price F (k^2000) .incoming *
      (2^18*k) ≤ 1 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  apply (h.angle_raw (by positivity)).trans
  calc
    _ ≤ 2^23 * F^9 * k^22 * (F*r^19) / r^20 * F^4 := by have := h.normalized; gcongr
    _ = 2^23 * F^14 * k^22 / r := by field_simp
    _ ≤ 1 := (div_le_one hr).mpr ((h.large.suppress (by decide)
      (by decide) (by decide)).trans h.lower)

lemma bounded_budget (hw : w ≤ k^2) :
    slabRate F w l * (angularShell F r D w l ((F*r^20)^2)).Price F (k^2000) .incoming *
      (2^18*k) ≤ 1 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  apply (h.angle_raw (sq_nonneg _)).trans
  calc
    _ = (2^23 * F^11 * k^22) * (r^20 * (w^2 * loss F r w l) * k^496) / k^496 := by
      field_simp
    _ ≤ (2^23 * F^11 * k^22) * F^2 / k^496 := by have := h.bounded_loss hw; gcongr
    _ = 2^23 * F^13 * k^22 / k^496 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (h.large.suppress (by decide) (by decide) (by decide))

lemma tube_budget {Q : ℝ} (hq : 0 < Q) (hw : 2 ≤ w) (i : Fin 3) (b : Bool) :
    slabRate F w l * (tubeShell F r D w l Q).Price F (k^2000) (.tube i b) *
      (2^18*k) ≤ 1 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  apply (h.tube_raw hq hw i b).trans
  calc
    _ = 2^24 * F^11 * k^22 * (r^24 * loss F r w l * k^500) / k^500 := by field_simp
    _ ≤ 2^24 * F^11 * k^22 * (2^4 * F^4) / k^500 := by have := h.aimed_loss; gcongr
    _ = 2^28 * F^15 * k^22 / k^500 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (h.large.suppress (by decide) (by decide) (by decide))

end Slab

end PhaseChange
end TruthMines.FiveBody
