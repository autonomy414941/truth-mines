module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Binary orthogonality in six coordinates. The two letters of each
message are inputs to the two graphs in Zeiss's construction near six,
with one extra vertex joined to the complementary graph. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

abbrev F := ZMod 2
abbrev Space := Fin 6 → F
abbrev Point := {x : Space // x ⬝ᵥ x = 1}

theorem bit (x : F) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] theorem twice (x : F) : x + x = 0 := by revert x; decide
@[simp] theorem twice_vec (x : Space) : x + x = 0 := funext fun i => twice (x i)

def axis (i : Fin 6) : Space := Pi.single i 1

@[simp] theorem axis_left (i : Fin 6) (x : Space) : axis i ⬝ᵥ x = x i := by
  simp [axis, single_dotProduct]

@[simp] theorem axis_right (i : Fin 6) (x : Space) : x ⬝ᵥ axis i = x i := by
  simp [axis, dotProduct_single]

@[simp] theorem axis_apply (i j : Fin 6) : axis i j = if j = i then 1 else 0 := by
  simp [axis, Pi.single_apply]

def unitPt (i : Fin 6) : Point := ⟨axis i, by simp⟩

theorem point_card : Fintype.card Point = 32 := by
  let e : Point ≃ {x : Space // ¬ x ⬝ᵥ x = 1} :=
    { toFun := fun x => ⟨x.val + axis 0, by
        simp [add_dotProduct, dotProduct_add, x.property, add_assoc,
          ← add_assoc (x.val 0) (x.val 0)]
        ⟩
      invFun := fun x => ⟨x.val + axis 0, by
        have hx := (bit (x.val ⬝ᵥ x.val)).resolve_right x.property
        simp [add_dotProduct, dotProduct_add, hx,
          ← add_assoc (x.val 0) (x.val 0)]
        ⟩
      left_inv := fun _ => Subtype.ext (by simp [add_assoc])
      right_inv := fun _ => Subtype.ext (by simp [add_assoc]) }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype_compl] at h
  have hc : Fintype.card Space = 64 := by simp [Space, F, ZMod.card]
  change Fintype.card Point = _ - Fintype.card Point at h
  omega

def partner : SimpleGraph (Option Point) where
  Adj
    | none, none => False
    | none, some _ | some _, none => True
    | some x, some y => x ≠ y ∧ x.val ⬝ᵥ y.val ≠ 0
  symm.symm x y := by
    cases x <;> cases y <;> try exact id
    exact fun h => ⟨Ne.symm h.1, by rw [dotProduct_comm]; exact h.2⟩
  loopless.irrefl x := by cases x <;> simp

abbrev Letter := Fin 38

def letters : Letter ≃ Point ⊕ Fin 6 := Fintype.equivOfCardEq (by simp [point_card])

def first (i : Letter) : Point := Sum.elim id unitPt (letters i)
def second (i : Letter) : Option Point := Sum.elim some (fun _ => none) (letters i)

theorem split_letter (i j : Letter) (h : i ≠ j) :
    (first i).val ⬝ᵥ (first j).val = 0 ∨ partner.Adj (second i) (second j) := by
  have ne := letters.injective.ne h
  unfold first second
  cases e : letters i <;> cases d : letters j <;> rw [e,d] at ne
  · simp only [ne_eq, Sum.inl.injEq] at ne
    exact or_iff_not_imp_left.mpr fun h => ⟨ne,h⟩
  · exact Or.inr trivial
  · exact Or.inr trivial
  · simp only [ne_eq, Sum.inr.injEq] at ne
    left
    simp [unitPt, Ne.symm ne]

end TruthMines.Results.Switching
