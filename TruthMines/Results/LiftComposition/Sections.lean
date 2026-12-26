module

public import TruthMines.Results.LiftComposition.Grid
public import TruthMines.Results.LiftComposition.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Refresh one cell while summing over all computational basis environments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid

variable {I R : Type} [Fintype I] [Fintype R] {q : ℕ}

set_option synthInstance.maxSize 256

def insertAt (c : Cell I) (z : Packed I R q) (w : Word R) : Packed I R q :=
  (Function.update z.1 c w,z.2)

private def exchange (c : Cell I) : Equiv.Perm (Packed I R q × Word R) :=
  Function.Involutive.toPerm (fun p => (insertAt c p.1 p.2, p.1.1 c)) (by
    intro p
    simp [insertAt, Function.update_idem, Function.update_eq_self])

def mult (R : Type) [Fintype R] := (Fintype.card (Word R) : ℝ)

private theorem refresh (c : Cell I) (f : Packed I R q → ℝ) :
    ∑ z, ∑ w, f (insertAt c z w) = mult R * ∑ z, f z := by
  have h := Equiv.sum_comp (exchange c) (fun x : Packed I R q × Word R => f x.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₂ := Word R)] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h

variable (e : Bits q ≃ Letter R) (ψ : Raw I R q → ℂ)

def sectionAt (c : Cell I) (z : Packed I R q) : Wave R := fun w =>
  ψ ((pack e I).symm (insertAt c z w))

theorem section_unit (h : unit ψ) (c : Cell I) :
    ∑ z, ∑ w, ‖sectionAt e ψ c z w‖^2 = mult R := by
  rw [show (∑ z, ∑ w, ‖sectionAt e ψ c z w‖^2) =
    mult R * (∑ z, ‖ψ ((pack e I).symm z)‖^2) from
      refresh c (fun z => ‖ψ ((pack e I).symm z)‖^2),
    Equiv.sum_comp (pack e I).symm (fun x => ‖ψ x‖^2),show ∑ x, ‖ψ x‖^2 = 1 from h,mul_one]

theorem section_loss (c : Cell I) (a b : Vertex R) :
    ∑ z, reject (sectionAt e ψ c z) a b =
    mult R * ((∑ z, ‖ψ ((pack e I).symm z) +
      ψ ((pack e I).symm (turn c a b z))‖^2) / 4) := by
  let f := fun z => ‖ψ ((pack e I).symm z) + ψ ((pack e I).symm (turn c a b z))‖^2
  unfold reject
  rw [← sum_div,← mul_div_assoc,← refresh c f]
  congr 1
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  simp [f,sectionAt,turn,insertAt, Function.update_idem]

theorem product_state (w : Wave R) (h : unit w) (I : Type) [Fintype I] :
    ∃ ψ : Raw I R q → ℂ, unit ψ ∧
      ∀ c z, ∃ a : ℂ, sectionAt e ψ c z = a • w := by
  let v := fun _ : Cell I => w
  let p := fun z : Packed I R q =>
    if z.2 = (fun _ _ => false) then tensor v z.1 else 0
  refine ⟨p ∘ pack e I,?_,?_⟩
  · have hu := tensor_unit v (fun _ => h)
    unfold unit at hu ⊢
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (pack e I) (fun z => ‖p z‖^2), Fintype.sum_prod_type]
    simpa [p,apply_ite,norm_zero,ite_pow] using hu
  intro c z
  by_cases hz : z.2 = (fun _ _ => false)
  · refine ⟨∏ d ∈ univ.erase c, v d (z.1 d),?_⟩
    funext x
    simpa only [sectionAt, Function.comp_apply,Equiv.apply_symm_apply,p,insertAt,
      hz,↓reduceIte] using congrFun (tensor_slice v c z.1) x
  refine ⟨0,?_⟩
  funext x
  simp [sectionAt,insertAt,p,hz]

end Grid

end TruthMines.Results.LiftComposition
