module

public import TruthMines.OddTrace.Split

/-!
# A direct invariant detecting the nonsplit algebra

The full matrix algebra has a nonzero element x with xAx contained
in the scalar multiples of x. A matrix algebra over the division
quaternion in this construction admits no such element. This argument
works on the product algebra itself, without labelling its factors.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

namespace Spin

variable {F : Type*} [Field F] {b : F}

/-- A nonzero element whose sandwich products span a single line. -/
def HasLine (F : Type*) [Field F] (A : Type*) [Ring A] [Algebra F A] :=
  ∃ x : A, x ≠ 0 ∧ ∀ y : A, ∃ r : F, x*y*x = r • x

theorem transfer_line {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) (h : HasLine F B) : HasLine F A := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨e.symm x,fun eq => hx (e.symm.injective (eq.trans (map_zero _).symm)),?_⟩
  intro y
  obtain ⟨r,hr⟩ := he (e y)
  exact ⟨r,e.injective (by rw [map_mul,map_mul,map_smul,e.apply_symm_apply,hr])⟩

def unit00 (R : Type*) [Ring R] : Two R := !![1,0;0,0]

theorem four_line (F : Type*) [Field F] :
    HasLine F (Four F × Four F) := by
  let x : Four F := !![unit00 F,0;0,0]
  refine ⟨(x,0),?_,?_⟩
  · intro e
    have he := congrArg (fun t : Four F × Four F => t.1 0 0 0 0) e
    simp [x,unit00] at he
  intro y
  refine ⟨y.1 0 0 0 0,?_⟩
  apply Prod.ext
  · change x * y.1 * x = y.1 0 0 0 0 • x
    ext i j u v
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
      simp [x,unit00,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  · simp

theorem entry_sandwich (x : Block b) (i j : Fin 2) (d : D b) :
    (x * Matrix.single j i d * x) i j = x i j * d * x i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem no_line_block (hd : ∀ z : D b, z ≠ 0 → IsUnit z)
    (x : Block b) (hx : ∀ y : Block b, ∃ r : F, x*y*x = r • x) : x = 0 := by
  apply Matrix.ext
  intro i j
  change x i j = 0
  by_contra he
  let u := (hd _ he).unit
  let v : D b := ⟨0,1,0,0⟩
  obtain ⟨r,hr⟩ := hx (Matrix.single j i (v*↑(u⁻¹)))
  have hh := congrArg (fun m : Block b => m i j) hr
  change (x * Matrix.single j i (v*↑(u⁻¹)) * x) i j = r • x i j at hh
  rw [entry_sandwich,mul_assoc,mul_assoc,show (↑(u⁻¹) : D b) * x i j = 1 from u.inv_val,
    mul_one] at hh
  have hsc : (x i j) * (algebraMap F (D b) r) = r • x i j := by
    rw [← Algebra.commutes,← Algebra.smul_def]
  have hreal := (hd _ he).mul_right_inj.mp (hh.trans hsc.symm)
  have hi := congrArg QuaternionAlgebra.imI hreal
  simp [v,QuaternionAlgebra.algebraMap_eq] at hi

theorem no_line (hd : ∀ z : D b, z ≠ 0 → IsUnit z) :
    ¬HasLine F (Block b × Block b) := by
  rintro ⟨x,hx,he⟩
  apply hx
  apply Prod.ext
  · apply no_line_block hd
    intro y
    obtain ⟨r,hr⟩ := he (y,0)
    exact ⟨r,congrArg Prod.fst hr⟩
  · apply no_line_block hd
    intro y
    obtain ⟨r,hr⟩ := he (0,y)
    exact ⟨r,congrArg Prod.snd hr⟩

theorem division_not_split (hd : ∀ z : D b, z ≠ 0 → IsUnit z) :
    IsEmpty ((Block b × Block b) ≃ₐ[F] (Four F × Four F)) :=
  ⟨fun e => no_line hd (transfer_line e (four_line F))⟩

end Spin

end

end TruthMines.OddTrace
