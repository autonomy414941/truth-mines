module

public import TruthMines.Results.Switching.Binary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! Orthogonality of signs on odd-weight words, as in Appendix E of
Zeiss. This gives a centered real representation of the complementary
graph with squared norms three. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

def ones : Space := fun _ => 1

@[simp] theorem dot_ones (x : Point) : x.val ⬝ᵥ ones = 1 := by
  refine Eq.trans ?_ x.property
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rcases bit (x.val i) with h|h <;> simp [h,ones]

def flipBits (v : Space) (hv : v ⬝ᵥ v = 0) : Equiv.Perm Point where
  toFun x := ⟨x.val + v, by simp [add_dotProduct, dotProduct_add, hv, x.property,
    dotProduct_comm v x.val,add_assoc]⟩
  invFun x := ⟨x.val + v, by simp [add_dotProduct, dotProduct_add, hv, x.property,
    dotProduct_comm v x.val,add_assoc]⟩
  left_inv x := Subtype.ext (by simp [add_assoc])
  right_inv x := Subtype.ext (by simp [add_assoc])

def antipode := flipBits ones (by decide)

theorem anti_val (x : Point) : (antipode x).val = x.val + ones := rfl
theorem anti_ne (x : Point) : antipode x ≠ x := by
  intro h
  have t := (congrArg (fun y : Point => x.val ⬝ᵥ y.val) h)
  simp [anti_val,dotProduct_add,x.property] at t

def sign (x : F) : ℝ := if x = 0 then 1 else -1

theorem sign_add (x y : F) : sign (x+y) = sign x * sign y := by
  rcases bit x with a|a <;> rcases bit y with b|b <;> rw [a,b] <;> simp [sign]

def character (x : Point) (z : Point) : ℝ := sign (x.val ⬝ᵥ z.val)

theorem sign_flip (x z : Point) : character x (antipode z) = -character x z := by
  simp [character, anti_val,dotProduct_add,sign_add,show sign 1 = -1 by simp [sign]]

theorem char_self (x : Point) : character x ⬝ᵥ character x = 32 := by
  change ∑ z : Point, character x z * character x z = 32
  have h (z : Point) : character x z * character x z = 1 := by
    simp [character,← sign_add,show sign 0 = 1 by simp [sign]]
  simp only [h,sum_const,card_univ,point_card, nsmul_eq_mul]
  norm_num

theorem sides {x y : Point} (h : x ≠ y) (e : x.val ⬝ᵥ y.val ≠ 0) :
    ∃ i j, (x.val+y.val) i = 0 ∧ (x.val+y.val) j = 1 := by
  have h0 : ∃ i, (x.val+y.val) i = 0 := by
    by_contra! hh
    have a : x.val+y.val = ones := funext fun i => (bit _).resolve_left (hh i)
    have b := dot_ones x
    rw [← a,dotProduct_add,x.property,(bit _).resolve_left e,twice] at b
    exact zero_ne_one b
  have h1 : ∃ j, (x.val+y.val) j = 1 := by
    by_contra! hh
    have a : x.val+y.val = 0 := funext fun i => (bit _).resolve_right (hh i)
    have b := congrArg (fun v => v + y.val) a
    simp [add_assoc] at b
    exact h (Subtype.ext b)
  exact ⟨h0.choose,h1.choose,h0.choose_spec,h1.choose_spec⟩

theorem char_edge {x y : Point} (h : x ≠ y) (e : x.val ⬝ᵥ y.val ≠ 0) :
    character x ⬝ᵥ character y = 0 := by
  obtain ⟨i,j,hi,hj⟩ := sides h e
  have ne : i ≠ j := by rintro rfl; exact zero_ne_one (hi.symm.trans hj)
  let v := axis i + axis j
  have hv : v ⬝ᵥ v = 0 := by simp [v,add_dotProduct,dotProduct_add,ne,Ne.symm ne]
  have hw : (x.val+y.val) ⬝ᵥ v = 1 := by
    unfold v
    rw [dotProduct_add, axis_right,axis_right,hi,hj,zero_add]
  have opposite (z : Point) :
      character x (flipBits v hv z) * character y (flipBits v hv z) =
        -(character x z * character y z) := by
    unfold character
    rw [← sign_add,← sign_add,← add_dotProduct,← add_dotProduct]
    change sign ((x.val+y.val) ⬝ᵥ (z.val + v)) = _
    rw [dotProduct_add,hw,sign_add]
    simp [show sign 1 = -1 by simp [sign]]
  have a := Equiv.sum_comp (flipBits v hv) (fun z => character x z * character y z)
  simp_rw [opposite,sum_neg_distrib] at a
  change ∑ z : Point, character x z * character y z = 0
  exact eq_zero_of_neg_eq a

end TruthMines.Results.Switching
