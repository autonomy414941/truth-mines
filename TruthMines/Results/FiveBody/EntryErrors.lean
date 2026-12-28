module

public import TruthMines.Results.FiveBody.EntrySpeed

/-!
# Comparing the backward error, opening radius and exterior spin
with the grid windows
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

namespace EntryConstants
variable (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (ht : t ∈ Icc 0 E)
include h hs ht

omit h in
lemma error_bound : traceError m t m.extent d r (1/r) ≤ errorCoeff m E m.extent d * r^2 := by
  apply (error_scale m hs.dims.one m.extent_pos.le).trans
  have := m.total_pos
  have := ht.1
  unfold errorCoeff
  gcongr
  exact ht.2

lemma trace_short (hg : k^800 ≤ X.clearance₃ m t) :
    2*traceError m t m.extent d r (1/r) ≤ X.clearance₃ m t := by
  have ha := hs.dims
  have hk := ha.large
  have hp := hk.kpos
  apply le_trans (mul_le_mul_of_nonneg_left (error_bound (d := d) hs ht) (by norm_num))
  rw [← mul_assoc]
  exact (mul_le_mul (h.error.trans hk.le) (ha.powered_high 2) (sq_nonneg _) hp.le).trans
    ((pow_succ' k (101*2)).symm.le.trans ((hk.power (by decide)).trans hg))

lemma tube_radius {Q : ℝ} (hq : 0 < Q) (b : Bool) :
    2*traceError m t m.extent d r (1/r)*(2*r^20)/Q/|slope m b| ≤ F*r^22/Q := by
  have hr := hs.dims.pos
  calc
    _ ≤ 2*(errorCoeff m E m.extent d*r^2)*(2*r^20)/Q/|slope m b| := by
      have := error_bound (d := d) hs ht
      gcongr
    _ = (4*errorCoeff m E m.extent d/|slope m b|)*r^22/Q := by ring
    _ ≤ F*r^22/Q := by have := h.tube b; gcongr

lemma angular_limit (ha : ‖X.out.orbitSpin t‖ ≤
    spinLimit m t r (1/r) (R*r^20) (2*r^20) ((2*E)^2)) :
    Angular X m t F r := by
  have hh := spin_scale (T := t) (U := 2) m hs.dims.one ht.1
    (sq_nonneg (2*E)) (by norm_num) h.radius
  have he : spinCoeff m t R 2 ((2*E)^2) ≤ spinCoeff m E R 2 ((2*E)^2) := by
    have := m.total_pos
    have := h.radius
    have := ht.1
    have := ht.2
    have := ht.1.trans ht.2
    unfold spinCoeff speedCoeff
    gcongr
  have hu := mul_le_mul_of_nonneg_left he m.outer.μ_pos.le
  unfold Angular
  refine (mul_le_mul_of_nonneg_left (ha.trans hh) m.outer.μ_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu.trans h.spin) (pow_nonneg hs.dims.pos.le _)

end EntryConstants
end TruthMines.FiveBody
