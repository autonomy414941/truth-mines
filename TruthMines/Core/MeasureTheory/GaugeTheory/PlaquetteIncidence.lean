module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import Mathlib.Data.Fin.VecNotation

/-! # Incidence of oriented plaquette edges on four-dimensional periodic lattices -/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

/-- The four link occurrences of an oriented plaquette (including multiplicity on thin tori). -/
def plaquetteEdge {L : Fin 4 → ℕ} (p : Plaquette4D L) (i : Fin 4) : Link4D L :=
  ![(p.1.1, p.1.2.1), (shiftSite p.1.1 p.1.2.1, p.1.2.2),
    (shiftSite p.1.1 p.1.2.2, p.1.2.1), (p.1.1, p.1.2.2)] i

/-- A plaquette with a marked boundary occurrence. -/
abbrev Slot (L : Fin 4 → ℕ) := Plaquette4D L × Fin 4

/-- Underlying positively oriented link of a marked boundary occurrence. -/
def slotLink {L : Fin 4 → ℕ} (q : Slot L) : Link4D L := plaquetteEdge q.1 q.2

/-- Marked boundary occurrences incident on one positively oriented link. -/
def incidentSlots {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Finset (Slot L) := Finset.univ.filter fun q => slotLink q = e

private theorem shiftSite_injective_forTransport {L : Fin 4 → ℕ} (μ : Fin 4) :
    Function.Injective (fun x : Site4D L => shiftSite x μ) := by
  intro x y he
  funext ν
  have hv := congrFun he ν
  by_cases h : ν = μ
  · subst ν
    simpa [shiftSite] using hv
  · simpa [shiftSite, Function.update_of_ne h] using hv

private abbrev Orientation := {r : Fin 4 × Fin 4 // r.1 < r.2}

/-- At most six marked plaquette occurrences touch each link, including on thin tori. -/
theorem incidentSlots_card_le_six {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    (incidentSlots e).card ≤ 6 := by
  let code (q : Slot L) : Orientation × Fin 4 := (⟨q.1.1.2, q.1.2⟩, q.2)
  let ports (μ : Fin 4) : Finset (Orientation × Fin 4) :=
    Finset.univ.filter fun q => (if q.2 = 0 ∨ q.2 = 2 then q.1.1.1 else q.1.1.2) = μ
  have h : (incidentSlots e).card ≤ (ports e.2).card := by
    refine Finset.card_le_card_of_injOn code ?_ ?_
    · rintro ⟨⟨⟨x,a,b⟩,hab⟩,i⟩ hi
      have he := congrArg Prod.snd (Finset.mem_filter.1 hi).2
      fin_cases i <;> simpa [ports, code, slotLink, plaquetteEdge] using he
    · rintro ⟨⟨⟨x,a,b⟩,hab⟩,i⟩ hi ⟨⟨⟨y,c,d⟩,hcd⟩,j⟩ hj he
      have ha : a = c := congrArg (fun k : Orientation × Fin 4 => k.1.1.1) he
      have hb : b = d := congrArg (fun k : Orientation × Fin 4 => k.1.1.2) he
      have hij : i = j := congrArg Prod.snd he
      subst c; subst d; subst j
      have hE : plaquetteEdge (L := L) ⟨(x,a,b),hab⟩ i =
          plaquetteEdge (L := L) ⟨(y,a,b),hcd⟩ i := by
        exact (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
      have hxy : x = y := by
        have hsites := congrArg Prod.fst hE
        fin_cases i
        · exact hsites
        · exact shiftSite_injective_forTransport a hsites
        · exact shiftSite_injective_forTransport b hsites
        · exact hsites
      subst y
      rfl
  have hc (μ : Fin 4) : (ports μ).card = 6 := by fin_cases μ <;> decide
  exact h.trans_eq (hc _)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
