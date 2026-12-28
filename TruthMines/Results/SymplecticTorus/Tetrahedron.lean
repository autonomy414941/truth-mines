module

public import TruthMines.Results.SymplecticTorus.Example
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Tetrahedron

open SumZero

/-! The three colors are the pairs of opposite edges of a tetrahedron.
Rotations act on colors by translations modulo three. -/

abbrev B := Fin 4

def color : B → B → ZMod 3 :=
  ![![0,0,1,2],![0,0,2,1],![1,2,0,0],![2,1,0,0]]

def χ (a : Equiv.Perm B) := color (a 0) (a 1)

def rotations : Subgroup (Equiv.Perm B) where
  carrier := {a | ∀ i j, i ≠ j → color (a i) (a j) = color i j + χ a}
  one_mem' := fun _ _ _ => (add_zero _).symm
  mul_mem' := by
    intro a b ha hb i j hij
    change color (a (b i)) (a (b j)) = color i j + color (a (b 0)) (a (b 1))
    rw [ha _ _ (b.injective.ne hij),hb _ _ hij,ha _ _ (b.injective.ne (by decide)),add_assoc]
    rfl
  inv_mem' := by
    intro a ha i j hij
    have h (r t : B) (hne : r ≠ t) :
        color (a⁻¹ r) (a⁻¹ t) = color r t - χ a := by
      have e := ha _ _ ((a⁻¹).injective.ne hne)
      simp only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at e
      exact eq_sub_of_add_eq e.symm
    change _ = color i j + color (a⁻¹ 0) (a⁻¹ 1)
    rw [h _ _ hij,h _ _ (by decide)]
    change _ = _ + (0 - χ a)
    rw [zero_sub,sub_eq_add_neg]

local instance (a : Equiv.Perm B) : Decidable (a ∈ rotations) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → color (a i) (a j) = color i j + χ a))

abbrev H := ↥rotations

lemma transitive (i j : B) : ∃ a : H, a.val i = j := by
  have step (k : B) : ∃ a : H, a.val 0 = k := by
    fin_cases k
    · exact ⟨1,rfl⟩
    · exact ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3,by decide⟩,rfl⟩
    · exact ⟨⟨Equiv.swap 0 2 * Equiv.swap 1 3,by decide⟩,rfl⟩
    · exact ⟨⟨Equiv.swap 0 3 * Equiv.swap 1 2,by decide⟩,rfl⟩
  obtain ⟨a,ha⟩ := step i
  obtain ⟨b,hb⟩ := step j
  refine ⟨b * a⁻¹,?_⟩
  change b.val (a.val⁻¹ i) = j
  rw [← ha,Equiv.Perm.inv_def,Equiv.symm_apply_apply,hb]

def cycle : H := ⟨Equiv.swap 1 2 * Equiv.swap 2 3,by decide⟩

lemma add (a b : H) : χ (a * b).val = χ a.val + χ b.val := by
  rw [add_comm]
  exact a.property _ _ (b.val.injective.ne (show (0 : B) ≠ 1 by decide))

def reindex : H →* MulAut (B → P) where
  toFun a :=
    { toFun := fun v i => v (a.val⁻¹ i)
      invFun := fun v i => v (a.val i)
      left_inv := fun v => funext fun i => congrArg v (a.val.symm_apply_apply i)
      right_inv := fun v => funext fun i => congrArg v (a.val.apply_symm_apply i)
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun _ _ => rfl

abbrev Wreath := (B → P) ⋊[reindex] H

instance : Finite Wreath := Finite.of_equiv _ SemidirectProduct.equivProd.symm

def inside (i : B) (p : P) : Wreath := ⟨Pi.mulSingle i p,1⟩

def outside (a : H) : Wreath := ⟨1,a⟩

end TruthMines.Results.SymplecticTorus.Tetrahedron
