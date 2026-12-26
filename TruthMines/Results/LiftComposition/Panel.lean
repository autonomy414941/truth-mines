module

public import TruthMines.Results.LiftComposition.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two selected lanes undergo an exchange, with identity on all other qubits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid

variable {I R : Type} [Fintype I] {q : ℕ}


def fstQ (i : Fin q) : Fin (q+q) := finSumFinEquiv (.inl i)
def sndQ (i : Fin q) : Fin (q+q) := finSumFinEquiv (.inr i)

theorem sides {P : Fin (q+q) → Prop} (a : ∀ l, P (fstQ l)) (b : ∀ l, P (sndQ l)) :
    ∀ l, P l := by
  intro x
  obtain ⟨l,rfl⟩ := (finSumFinEquiv (m := q) (n := q)).surjective x
  cases l
  · apply a
  apply b

def flipBits (x : Bits (q+q)) (l : Fin (q+q)) : Bool :=
  Sum.elim (fun i => x (sndQ i)) (fun i => x (fstQ i)) (finSumFinEquiv.symm l)

theorem flip_involutive : Function.Involutive (flipBits (q := q)) := by
  intro x
  funext l
  revert l
  apply sides <;> intro l <;>
    simp only [flipBits, fstQ,sndQ,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

def panel (q : ℕ) (c : Cell I) (a b : Vertex R) (l : Fin (q+q)) :
    Site (I × R) × Fin (Width I q) :=
  Sum.elim (addr q c a) (addr q c b) (finSumFinEquiv.symm l)

theorem panel_left (c : Cell I) (a b : Vertex R) (l : Fin q) :
    panel q c a b (fstQ l) = addr q c a l := by
  simp only [panel,fstQ,Equiv.symm_apply_apply,Sum.elim_inl]
theorem panel_right (c : Cell I) (a b : Vertex R) (l : Fin q) :
    panel q c a b (sndQ l) = addr q c b l := by
  simp only [panel,sndQ,Equiv.symm_apply_apply,Sum.elim_inr]

variable (e : Bits q ≃ Letter R)

theorem spectators (c : Cell I) (a b : Vertex R) (x : Raw I R q) :
    ∀ z ∉ Set.range (panel q c a b), Function.uncurry (perm e c a b x) z =
      Function.uncurry x z := by
  rintro ⟨v,k⟩
  cases v with
  | inr => intro; rfl
  | inl v =>
    obtain ⟨⟨i,l⟩,rfl⟩ := (lane I q).surjective k
    obtain ⟨⟨d,w⟩,hw⟩ := (seat I R).surjective (v,i)
    have ht : (Sum.inl v, lane I q (i,l)) = addr q d w l := by simp [addr,hw]
    rw [ht]
    intro hz
    rw [address e, address e x,perm,Equiv.apply_symm_apply]
    by_cases hd : d = c
    · subst d
      have ha : w ≠ a := by rintro rfl; exact hz ⟨fstQ l,panel_left ..⟩
      have hb : w ≠ b := by rintro rfl; exact hz ⟨sndQ l,panel_right ..⟩
      simp [turn,Equiv.swap_apply_of_ne_of_ne ha hb]
    simp [turn,hd]

theorem selected (c : Cell I) (a b : Vertex R) (x : Raw I R q) :
    Function.uncurry (perm e c a b x) ∘ panel q c a b =
      flipBits (Function.uncurry x ∘ panel q c a b) := by
  funext l
  revert l
  apply sides
  · intro i
    have h (y : Bits (q+q)) : flipBits y (fstQ i) = y (sndQ i) := by
      simp only [flipBits,fstQ,Equiv.symm_apply_apply,Sum.elim_inl]
    rw [h,Function.comp_apply,Function.comp_apply,panel_left,panel_right,
      address e,address e x,perm,Equiv.apply_symm_apply]
    simp [turn]
  intro i
  have h (y : Bits (q+q)) : flipBits y (sndQ i) = y (fstQ i) := by
    simp only [flipBits,sndQ,Equiv.symm_apply_apply,Sum.elim_inr]
  rw [h,Function.comp_apply,Function.comp_apply,panel_right,panel_left,
    address e,address e x,perm,Equiv.apply_symm_apply]
  simp [turn]

end Grid

end TruthMines.Results.LiftComposition
