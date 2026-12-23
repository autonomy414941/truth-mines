module

public import TruthMines.ThermalPressure.Wall

/-!
# Incidence bounds on all spatial periods
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

abbrev Point (L : ℕ) := Site4D (sliceLengths (cube L))

omit [NeZero L] in
section

def first (f : Face L) : Edge L := ⟨(f.1.1.1, f.1.1.2.1), f.2⟩

def second (f : Face L) : Edge L :=
  ⟨(shiftSite f.1.1.1 f.1.1.2.1, f.1.1.2.2), both_ne L f⟩

def third (f : Face L) : Edge L :=
  ⟨(shiftSite f.1.1.1 f.1.1.2.2, f.1.1.2.1), f.2⟩

def fourth (f : Face L) : Edge L := ⟨(f.1.1.1, f.1.1.2.2), both_ne L f⟩

/-- The four plaquette edges as a set. Degeneracies at spatial period
one are allowed in the upper estimates. -/
def sides (f : Face L) : Finset (Edge L) := {first f, second f, third f, fourth f}

theorem sides_card (f : Face L) : (sides f).card ≤ 4 := by
  unfold sides
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem linkLift (U : Slice L) (e : Edge L) : sliceLift U e.1 = U e := by
  simp only [sliceLift, dite_eq_left e.2]

theorem face_formula (U : Slice L) (f : Face L) :
    plaquetteHolonomy (sliceLift U) f.1 =
      U (first f) * U (second f) * (U (third f))⁻¹ * (U (fourth f))⁻¹ := by
  rw [← linkLift U (first f), ← linkLift U (second f), ← linkLift U (third f), ← linkLift U (fourth f)]
  rfl

end

/-- The bounded incidence lists of the periodic lattice. -/
def incident (e : Edge L) : Finset (Face L) := Finset.univ.filter fun f => e ∈ sides f

theorem mem_incident (e : Edge L) (f : Face L) : f ∈ incident e ↔ e ∈ sides f := by
  simp [incident]

omit [NeZero L] in
private theorem unshift (a : Point L) (i : Fin 4) :
    Function.update (shiftSite a i) i (shiftSite a i i - 1) = a := by
  simp [shiftSite]

theorem incident_card (e : Edge L) : (incident e).card ≤ 80 := by
  let S := insert e.1.1 (Finset.univ.image (fun i : Fin 4 =>
    Function.update e.1.1 i (e.1.1 i - 1)))
  have hs : S.card ≤ 5 := by
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ (Finset.card_image_le.trans (by simp))
  have he (f : Face L) (h : f ∈ incident e) : f.1.1.1 ∈ S := by
    rw [mem_incident] at h
    simp only [sides, Finset.mem_insert, Finset.mem_singleton] at h
    unfold S
    rcases h with h|h|h|h
    · rw [h]
      exact Finset.mem_insert_self ..
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨f.1.1.2.1, Finset.mem_univ _, unshift f.1.1.1 _⟩)
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨f.1.1.2.2, Finset.mem_univ _, unshift f.1.1.1 _⟩)
    · rw [h]
      exact Finset.mem_insert_self ..
  have hm : (incident e).card ≤ (S ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4))).card := by
    apply Finset.card_le_card_of_injOn (fun f : Face L => f.1.1)
    · exact fun f hf => Finset.mem_product.mpr ⟨he f hf, Finset.mem_univ _⟩
    exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hm
  omega

def touched (s : Finset (Edge L)) : Finset (Face L) := s.biUnion incident

def shell (s : Finset (Edge L)) : Finset (Edge L) := s ∪ (touched s).biUnion sides

theorem mem_touched (s : Finset (Edge L)) (f : Face L) :
    f ∈ touched s ↔ ∃ e ∈ s, e ∈ sides f := by
  simp only [touched, Finset.mem_biUnion, mem_incident]

theorem touched_card (s : Finset (Edge L)) : (touched s).card ≤ s.card * 80 := by
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum (fun e _ => incident_card e)).trans (by simp)

theorem shell_card (s : Finset (Edge L)) : (shell s).card ≤ s.card * 321 := by
  apply (Finset.card_union_le _ _).trans
  have he : ((touched s).biUnion sides).card ≤ (touched s).card * 4 := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (fun f _ => sides_card f)).trans (by simp)
  have ht := touched_card s
  omega

end TruthMines.ThermalPressure
