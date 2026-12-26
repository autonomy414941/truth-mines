module

public import TruthMines.Results.WilsonSlabOverlap.SlabGraph
public import TruthMines.Results.WilsonSlabOverlap.Marginals

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient
open scoped Quaternion
variable {n : ℕ}

/-- Spatial edge at the upper boundary of the slab. -/
def upper (x : Site n) (a : Fin 4) : Edge n := (shiftSite x 0,a)
def timeLink (U : Field n) (x : Site n) := U (x,0)

def ribbon (U : Field n) (x : Site n) (a : Fin 4) :=
  (timeLink U x)⁻¹ * U (x,a) * timeLink U (shiftSite x a) * (U (upper x a))⁻¹

theorem ribbon_cycle (U : Field n) (x : Site n) {a : Fin 4} (ha : 0 < a) :
    cycle U (timeFace x a ha,1) = ribbon U x a := rfl

@[simp] theorem refresh_spatial (U W : Field n) (x : Site n) {a : Fin 4} (ha : 0 < a) :
    refresh U W (x,a) = U (x,a) := by simp [refresh,ha.ne']

theorem refresh_upper (U W : Field n) (x : Site n) {a : Fin 4} (ha : 0 < a) :
    refresh U W (upper x a) = U (upper x a) := refresh_spatial _ _ _ ha

theorem cycle_same (U W : Field n) (p : Face n) (i : Fin 4)
    (h : ¬(p.1.2.1 = 0 ∧ p.1.1 0 = 0)) :
    cycle U (p,i) = cycle (refresh U W) (p,i) := by
  refine cycle_congr (p,i) fun j => ?_
  rcases p with ⟨⟨x,a,c⟩,hac⟩
  change a < c at hac
  change ¬(a = 0 ∧ x 0 = 0) at h
  have hc : c ≠ 0 := by omega
  fin_cases j <;> simp [plaquetteEdge,refresh,hc,shift_other x hc,h]

theorem only_active (hn : 2 ≤ n) {x : Site n} (hx : x 0 = 0)
    {a : Fin 4} (ha : 0 < a) (p : Face n) (i : Fin 4)
    (hi : plaquetteEdge p i = upper x a)
    (h : p.1.2.1 = 0 ∧ p.1.1 0 = 0) : (p,i) = (timeFace x a ha,1) := by
  rcases p with ⟨⟨z,b,c⟩,hbc⟩
  obtain ⟨rfl,hz⟩ : b = 0 ∧ z 0 = 0 := h
  have hz' : z ≠ shiftSite x 0 := by
    intro he
    rw [he,shift_at,hx,zero_add] at hz
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero hz
  fin_cases i
  · simp [plaquetteEdge,upper,ha.ne] at hi
  · have h₁ : shiftSite z 0 = shiftSite x 0 := congrArg Prod.fst hi
    have h₂ : c = a := congrArg Prod.snd hi
    have h₃ : z = x := by
      simpa only [back_shift] using congrArg (fun v => back v 0) h₁
    subst z c
    rfl
  · simp [plaquetteEdge,upper,ha.ne] at hi
  · simp [plaquetteEdge,upper,hz'] at hi

variable [NeZero n]

theorem score_change (hn : 2 ≤ n) (U W : Field n) {x : Site n} (hx : x 0 = 0)
    {a : Fin 4} (ha : 0 < a) :
    score U (upper x a) - score (refresh U W) (upper x a) =
    (quat (ribbon U x a)).im - (quat (ribbon (refresh U W) x a)).im := by
  rw [score,score,← Finset.sum_sub_distrib]
  have hi : (timeFace x a ha,1) ∈ incidentSlots (upper x a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hi]
  · rfl
  · rintro ⟨p,i⟩ hp hne
    rw [cycle_same U W p i (fun h => hne
      (only_active hn hx ha p i (Finset.mem_filter.mp hp).2 h)),sub_self]

end TruthMines.Results.WilsonSlabOverlap
