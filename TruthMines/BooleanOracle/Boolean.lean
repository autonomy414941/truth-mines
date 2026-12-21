-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Tally
public import TruthMines.BooleanOracle.Reductions

/-!
# The Boolean closure in a complete-language presentation

Form classes by many-one maps to the inner language and the header
language. Close the former under Boolean operations. For any valid table
this closure is exactly the differences over the inner language, and even
the differences over the much smaller family of slot-occupancy tests.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
noncomputable section

abbrev Family := Set Language

def nand (X Y : Language) : Language := fun x ↦ !(X x && Y x)
def complement (X : Language) : Language := fun x ↦ !X x
def minus (X Y : Language) : Language := fun x ↦ diff (X x) (Y x)

def Co (C : Family) : Family := {X | complement X ∈ C}
def Difference (C : Family) : Family := {Z | ∃ X ∈ C, ∃ Y ∈ C, minus X Y = Z}

/-- Closure under the single functionally complete binary connective NAND. -/
inductive Built (C : Family) : Language → Prop
  | basic {X} (h : X ∈ C) : Built C X
  | gate {X Y} (hx : Built C X) (hy : Built C Y) : Built C (nand X Y)

def boolean (C : Family) : Family := {X | Built C X}

variable {C D : Family} {X Y : Language}

lemma Built.neg (hx : Built C X) : Built C (complement X) := by
  have h : complement X = nand X X := by funext x; simp [complement,nand]
  rw [h]
  exact hx.gate hx

lemma Built.subtract (hx : Built C X) (hy : Built C Y) : Built C (minus X Y) := by
  have h : minus X Y = complement (nand X (complement Y)) := by
    funext x; simp [minus,diff,complement,nand]
  rw [h]
  exact (hx.gate hy.neg).neg

lemma boolean_co (C : Family) : Co (boolean C) = boolean C := by
  ext X
  change Built C (complement X) ↔ Built C X
  refine ⟨fun h ↦ ?_,Built.neg⟩
  have he : complement (complement X) = X := by funext x; simp [complement]
  rw [← he]
  exact h.neg

lemma Difference.mono (h : C ⊆ D) : Difference C ⊆ Difference D := by
  rintro Z ⟨X,hx,Y,hy,rfl⟩
  exact ⟨X,h hx,Y,h hy,rfl⟩

lemma Difference.subset (C : Family) : Difference C ⊆ boolean C := by
  rintro Z ⟨X,hx,Y,hy,rfl⟩
  exact (Built.basic hx).subtract (.basic hy)

variable (F : Seeds) (P : Library) (A : Table)

def innerClass : Family := {X | ∃ e : MapExpr, ∀ x, X x = inner P (e.apply F x) A}
def headerClass : Family := {X | ∃ e : MapExpr, ∀ x, X x = (tagged P).answer (e.apply F x) A}
def slots : Family := {X | ∃ (e : MapExpr) (b : Bool), ∀ x, X x = mark (slot (e.apply F x) b) A}

lemma slots_inner : slots F A ⊆ innerClass F P A := by
  rintro X ⟨e,b,he⟩
  exact ⟨.cell e b,fun x ↦ (he x).trans (inner_cell P A _ _).symm⟩

lemma inner_difference : innerClass F P A ⊆ Difference (innerClass F P A) := by
  intro X hx
  refine ⟨X,hx,fun _ ↦ false,⟨.empty,fun x ↦ ?_⟩,?_⟩
  · change false = inner P Request.empty.encode A
    rw [inner_at]
    rfl
  · funext x; simp [minus,diff]

lemma difference_header : Difference (innerClass F P A) ⊆ headerClass F P A := by
  rintro Z ⟨X,⟨a,ha⟩,Y,⟨b,hb⟩,rfl⟩
  refine ⟨.gate false a b a b,fun x ↦ ?_⟩
  simp only [minus,ha,hb,MapExpr.apply,gate_answer,joinDiff,Bool.false_eq_true,ite_false]

lemma gate_header (hx : X ∈ Difference (innerClass F P A))
    (hy : Y ∈ Difference (innerClass F P A)) : nand X Y ∈ headerClass F P A := by
  obtain ⟨U,⟨a,ha⟩,V,⟨b,hb⟩,rfl⟩ := hx
  obtain ⟨W,⟨c,hc⟩,Z,⟨d,hd⟩,rfl⟩ := hy
  refine ⟨.gate true a b c d,fun x ↦ ?_⟩
  simp only [minus,nand,ha,hb,hc,hd,MapExpr.apply,gate_answer,joinDiff,ite_true]

variable {P A}

theorem Valid.header_slots (h : Valid (tagged P) A) :
    headerClass F P A ⊆ Difference (slots F A) := by
  rintro X ⟨e,he⟩
  let L (b : Bool) : Language := fun x ↦ mark (slot (e.apply F x) b) A
  refine ⟨L false,⟨e,false,fun _ ↦ rfl⟩,L true,⟨e,true,fun _ ↦ rfl⟩,?_⟩
  exact funext fun x ↦ (h.difference _).symm.trans (he x).symm

theorem Valid.boolean_difference (h : Valid (tagged P) A) :
    boolean (innerClass F P A) = Difference (innerClass F P A) := by
  refine Set.Subset.antisymm ?_ (Difference.subset _)
  intro X hx
  change Built _ _ at hx
  induction hx with
  | basic hX => exact inner_difference F P A hX
  | gate _ _ ihx ihy =>
    exact Difference.mono (slots_inner F P A) (h.header_slots F (gate_header F P A ihx ihy))

/-- This works for every intermediate class containing the slot tests,
including the unambiguous class in the standard machine interpretation. -/
theorem Valid.intermediate (h : Valid (tagged P) A)
    (hs : slots F A ⊆ C) (hc : C ⊆ innerClass F P A) :
    Difference C = headerClass F P A :=
  Set.Subset.antisymm
    (Set.Subset.trans (Difference.mono hc) (difference_header F P A))
    (Set.Subset.trans (h.header_slots F) (Difference.mono hs))

theorem Valid.collapse (h : Valid (tagged P) A) :
    boolean (innerClass F P A) = headerClass F P A ∧
    Difference (innerClass F P A) = headerClass F P A ∧
    Co (Difference (innerClass F P A)) = headerClass F P A ∧
    Difference (slots F A) = headerClass F P A := by
  have hd := h.intermediate F (slots_inner F P A) (Set.Subset.refl _)
  have hb := h.boolean_difference F
  refine ⟨hb.trans hd,hd,?_,h.intermediate F (Set.Subset.refl _) (slots_inner F P A)⟩
  rw [← hb,boolean_co,hb,hd]

end
end TruthMines.BooleanOracle.Oracle
