module

public import TruthMines.Results.FiveBody.ChartCost

/-!
# Paying the unit-size slab in a closest-pair chart
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def messengerSpeed (X : System) (m : Masses) (t : ℝ) := 1 + ‖X.momentum m t‖

structure UnitSlab (X : System) (m : Masses) (t F k r : ℝ) : Prop where
  dims : Slab F k r ‖(X.y m).q t‖ (messengerSpeed X m t) ‖X.rotation m t‖
  outer : ∀ e, OuterBound (outside X m e t) (F*r^20) (F*r^20) (F*r^20)
  binary : Core X m t (F/(r^20)^2) (F/r^20)
  rate : -X.rate m t ≤ F*messengerSpeed X m t

def Angular (X : System) (m : Masses) (t F r : ℝ) :=
  m.outer.μ * ‖X.out.orbitSpin t‖ ≤ F*r^19

def Target (X : System) (m : Masses) (t F r : ℝ) :=
  ∃ (i : Fin 3) (b : Bool),
    let z := tripleCenters X m t
    (z i - z 0).1 ≠ 0 ∧ aimed (z i - z 0).1 (z i - z 0).2 (X.momentum m t)
      (slope m b) (F*r^22/X.clearance₃ m t)

variable {X : System} {m : Masses} {t F k r : ℝ} {g : ENNReal}
namespace UnitSlab
variable (h : UnitSlab X m t F k r)
include h

lemma pays_rate :
    inward X m t ≤ ENNReal.ofReal (slabRate F (messengerSpeed X m t) ‖X.rotation m t‖) := by
  apply ENNReal.ofReal_le_ofReal
  rw [slabRate,div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_left h.rate (by unfold incomingWeight; positivity)

lemma angular_paid (hc : ChartCost X m t F k g)
    (ht : Angular X m t F r ∨ messengerSpeed X m t ≤ k^2) :
    inward X m t ≤ g := by
  let w := messengerSpeed X m t
  let D := ‖(X.y m).q t‖
  let l := ‖X.rotation m t‖
  let o := outside X m singlesFirst t
  have he := h.outer singlesFirst
  have hs := h.dims
  have hh (B : ℝ) (hb : B = F*r^19 ∨ B = (F*r^20)^2) (ho : ‖spin o.2.1.1 o.2.1.2‖ ≤ B)
      (hp : slabRate F w l * (angularShell F r D w l B).Price F (k^2000) .incoming *
        (2^18*k) ≤ 1) : inward X m t ≤ g := by
    refine h.pays_rate.trans (hc singlesFirst .incoming _ _ rfl (hs.angular_range hb)
      he h.binary ?_ rfl ?_ hp)
    · exact ⟨ho,half_le_self (norm_nonneg _),le_rfl,le_add_of_nonneg_left zero_le_one,
        le_max_left _ _⟩
    · have := hs.large.pos
      unfold slabRate messengerSpeed
      positivity
  rcases ht with ha|hb
  · have hh' : ‖spin o.2.1.1 o.2.1.2‖ ≤ F*r^19 := (singles_spin X m t).le.trans ha
    exact hh _ (Or.inl rfl) hh' hs.angular_budget
  · have hh' : ‖spin o.2.1.1 o.2.1.2‖ ≤ (F*r^20)^2 := by
      rw [sq]
      exact (norm_spin_le _ _).trans (mul_le_mul he.first he.fstMom (norm_nonneg _)
        ((norm_nonneg _).trans he.first))
    exact hh _ (Or.inr rfl) hh' (hs.bounded_budget hb)

lemma tube_paid (hc : ChartCost X m t F k g) (ht : Target X m t F r)
    (hw : 2 ≤ messengerSpeed X m t) (hq : 1 ≤ X.clearance₃ m t) :
    inward X m t ≤ g := by
  obtain ⟨i,b,hn,ha⟩ := ht
  obtain ⟨e,he⟩ := near_edge X m t
  let Q := X.clearance₃ m t
  let w := messengerSpeed X m t
  let o := outside X m e t
  have ho := h.outer e
  have hu : Q ≤ F*r^20 := he.symm.le.trans ho.first
  have hb : OuterBound o Q (F*r^20) (F*r^20) := ⟨ho.last,he.le,ho.fstMom,ho.sndMom⟩
  have hh : axis m e i o = tripleCenters X m t i - tripleCenters X m t 0 :=
    axis_exterior _ _ _ _
  have hs := h.dims
  have hv : w-1 = ‖X.momentum m t‖ := add_sub_cancel_left _ _
  have hq' := zero_lt_one.trans_le hq
  refine h.pays_rate.trans (hc e (.tube i b) _ _ rfl (hs.tube_range hq hu hw)
    hb h.binary ?_ hv ?_ (hs.tube_budget hq' hw i b))
  · exact ⟨by rw [show outside X m e t = o from rfl,hh]; exact hn,
      by rw [show outside X m e t = o from rfl,hh]; exact ha,norm_pos_iff.mp hs.dpos,le_rfl,
      by change (w-1)/2 ≤ _; rw [hv]; exact half_le_self (norm_nonneg _),hv.ge,le_max_left _ _⟩
  · have := hs.large.pos
    unfold slabRate messengerSpeed
    positivity

end UnitSlab

end PhaseChange
end TruthMines.FiveBody
