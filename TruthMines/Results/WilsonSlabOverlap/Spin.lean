module

public import TruthMines.Results.WilsonSlabOverlap.Marginals
public import TruthMines.Results.WilsonSlabOverlap.Rotation

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace
variable {n : ℕ}

def component (i : Fin 4) (q : ℍ) : ℝ := ![q.re,q.imI,q.imJ,q.imK] i

theorem spin_component (x : Site4D (box n)) (i : Fin 4) (W : Field n) :
    spin x i W = component i (quat (W (x,0))) := rfl

theorem continuous_spin (x : Site4D (box n)) (i : Fin 4) : Continuous (spin x i) := by
  have h : Continuous (component i) := by
    fin_cases i
    · exact Quaternion.continuous_re
    · exact Quaternion.continuous_imI
    · exact Quaternion.continuous_imJ
    · exact Quaternion.continuous_imK
  exact h.comp (continuous_quat.comp (continuous_apply (x,0)))

theorem spin_bdd (x : Site4D (box n)) (i : Fin 4) (W : Field n) : |spin x i W| ≤ 1 := by
  rw [spin_component]
  have h (q : ℍ) : |component i q| ≤ ‖q‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,norm2]
    fin_cases i <;> simp [component] <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI,
      sq_nonneg q.imJ, sq_nonneg q.imK]
  exact (h _).trans_eq (quat_norm _)

theorem overlap_sum (x : Site4D (box n)) (U V : Field n) :
    overlap U V x = ∑ i, spin x i U * spin x i V := by
  rw [overlap, halfTrace_eq]
  simp [spin_component, Fin.sum_univ_four, component]

theorem spin_refresh (x : Site4D (box n)) (hx : x 0 = 0) (i : Fin 4) (U W : Field n) :
    spin x i (refresh U W) = spin x i W := by
  simp [spin, refresh, hx]

def flipSpin : G := unquat (-1) (by simp)

theorem spin_neg (x : Site4D (box n)) (i : Fin 4) (W : Field n) :
    spin x i ((fun _ => flipSpin) * W) = -spin x i W := by
  fin_cases i <;> simp [spin_component, component,flipSpin]

variable [NeZero n]

/-- Every temporal plaquette meeting the updated slab uses exactly two spins. -/
theorem flip_weight (b : ℝ) (U W : Field n) :
    conditionalWeight b U ((fun _ => flipSpin) * W) = conditionalWeight b U W := by
  have h (p : Plaquette4D (box n)) :
      (quat (plaquetteHolonomy (refresh U ((fun _ => flipSpin) * W)) p)).re =
      (quat (plaquetteHolonomy (refresh U W) p)).re := by
    rcases p with ⟨⟨x,a,c⟩,hac⟩
    change a < c at hac
    have hc : c ≠ 0 := by omega
    have he : shiftSite x c 0 = x 0 := Function.update_of_ne hc.symm _ _
    by_cases ha : a = 0
    · subst a
      by_cases hx : x 0 = 0 <;>
        simp [plaquetteHolonomy, refresh, hc, he, hx, flipSpin]
    · simp [plaquetteHolonomy, refresh, ha, hc]
  unfold conditionalWeight boltzmannWeight wilsonAction
  simp_rw [Nat.cast_ofNat, halfTrace_eq, h]

end TruthMines.Results.WilsonSlabOverlap
