module

public import TruthMines.Results.WilsonSlabOverlap.Rotation
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient
open scoped Quaternion RealInnerProductSpace
variable {n : ℕ}

abbrev Site (n : ℕ) := Site4D (box n)
abbrev Edge (n : ℕ) := Link4D (box n)
abbrev Face (n : ℕ) := Plaquette4D (box n)
abbrev Corner (n : ℕ) := Slot (box n)

theorem shift_ne (hn : 2 ≤ n) (x : Site n) (a : Fin 4) : shiftSite x a ≠ x := by
  have := ZMod.nontrivial_iff.mpr (show n ≠ 1 by omega)
  intro he
  have h := congrFun he a
  change (Function.update x a (x a + 1)) a = x a at h
  rw [Function.update_self, add_eq_left] at h
  exact one_ne_zero h

theorem edge_inj (hn : 2 ≤ n) (p : Face n) : Function.Injective (plaquetteEdge p) := by
  rcases p with ⟨⟨x,a,b⟩, hab⟩
  change a < b at hab
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [plaquetteEdge, hab.ne, hab.ne', shift_ne hn, (shift_ne hn _ _).symm]

/-- Rebase and orient the boundary so the marked link is traversed last, backwards. -/
def cycle (U : Field n) (q : Corner n) : G :=
  let e := fun i => U (plaquetteEdge q.1 i)
  ![e 3 * e 2 * (e 1)⁻¹ * (e 0)⁻¹, (e 0)⁻¹ * e 3 * e 2 * (e 1)⁻¹,
    (e 3)⁻¹ * e 0 * e 1 * (e 2)⁻¹, e 0 * e 1 * (e 2)⁻¹ * (e 3)⁻¹] q.2

theorem cycle_congr {U V : Field n} (q : Corner n)
    (h : ∀ i, U (plaquetteEdge q.1 i) = V (plaquetteEdge q.1 i)) :
    cycle U q = cycle V q := by simp only [cycle, h]

theorem cycle_continuous (q : Corner n) : Continuous (fun U : Field n => cycle U q) := by
  rcases q with ⟨p,i⟩
  fin_cases i <;> simp [cycle] <;> fun_prop

theorem re_gmul (g h : G) : (quat (g * h)).re = (quat (h * g)).re := by
  rw [quat_mul, re_swap, quat_mul]

@[simp] theorem re_ginv (g : G) : (quat g⁻¹).re = (quat g).re := by simp

theorem cycle_re (U : Field n) (p : Face n) (i : Fin 4) :
    (quat (cycle U (p,i))).re = (quat (plaquetteHolonomy U p)).re := by
  let a := U (plaquetteEdge p 0)
  let b := U (plaquetteEdge p 1)
  let c := U (plaquetteEdge p 2)
  let d := U (plaquetteEdge p 3)
  change _ = (quat (a * b * c⁻¹ * d⁻¹)).re
  fin_cases i
  · change (quat (d * c * b⁻¹ * a⁻¹)).re = _
    rw [← re_ginv (a * b * c⁻¹ * d⁻¹), show d * c * b⁻¹ * a⁻¹ =
      (a * b * c⁻¹ * d⁻¹)⁻¹ by group]
  · change (quat (a⁻¹ * d * c * b⁻¹)).re = _
    rw [show a⁻¹ * d * c * b⁻¹ = a⁻¹ * (d * c * b⁻¹) by group,
      re_gmul, ← re_ginv (a * b * c⁻¹ * d⁻¹), show d * c * b⁻¹ * a⁻¹ =
      (a * b * c⁻¹ * d⁻¹)⁻¹ by group]
  · change (quat (d⁻¹ * a * b * c⁻¹)).re = _
    rw [show d⁻¹ * a * b * c⁻¹ = d⁻¹ * (a * b * c⁻¹) by group, re_gmul]
  · rfl

variable [NeZero n]

def score (U : Field n) (e : Edge n) : ℍ :=
  ∑ q ∈ incidentSlots e, (quat (cycle U q)).im

theorem continuous_score (e : Edge n) : Continuous (fun U : Field n => score U e) :=
  continuous_finsetSum _ fun q _ =>
    Quaternion.continuous_im.comp (continuous_quat.comp (cycle_continuous q))

theorem score_congr {U V : Field n} (e : Edge n)
    (h : ∀ p : Face n, ∀ i, plaquetteEdge p i = e →
      ∀ j, U (plaquetteEdge p j) = V (plaquetteEdge p j)) :
    score U e = score V e := by
  refine Finset.sum_congr rfl fun ⟨p,i⟩ hpi => ?_
  rw [cycle_congr (p,i) (h p i (Finset.mem_filter.mp hpi).2)]

end TruthMines.Results.WilsonSlabOverlap
