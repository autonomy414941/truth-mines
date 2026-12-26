module

public import TruthMines.Core.InformationTheory.SubsetEntropy
public import TruthMines.Results.AdderCorner.Statement

/-!
# Uniform binary words and coordinate restrictions
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real TruthMines.Core.InformationTheory
open scoped Classical

variable {I Ω Γ : Type} [Fintype Ω] [Fintype Γ]

theorem exchange (p : Law Ω) (q : Law Γ) (f : Ω → Γ → ℝ) :
    p.mean (fun a ↦ q.mean (f a)) = q.mean (fun b ↦ p.mean (fun a ↦ f a b)) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

abbrev fair (I : Type) [Fintype I] := Law.uniform (Word I)

def restrict (s : Finset I) (x : Word I) : Word I := fun i ↦ if i ∈ s then x i else false

def mask (s : Finset I) (r x : Word I) : Word I := fun i ↦ restrict s x i && r i

@[simp] theorem restrict_univ [Fintype I] (x : Word I) : restrict univ x = x := by
  funext i
  simp [restrict]

theorem restrict_grow (p : Law Ω) (X : Ω → Word I) (s : Finset I) (i : I) :
    p.info (restrict (insert i s) ∘ X) =
    p.info (Law.join (restrict s ∘ X) (fun a ↦ X a i)) := by
  apply p.info_eq
  intro a b
  simp only [Law.join,Prod.mk.injEq,comp_apply]
  constructor
  · intro h
    refine ⟨?_,by simpa [restrict] using congrFun h i⟩
    funext j
    by_cases hj : j ∈ s
    · simpa [restrict,hj] using congrFun h j
    · simp [restrict,hj]
  · rintro ⟨h,e⟩
    funext j
    by_cases hj : j = i
    · simp [restrict,hj,e]
    · simpa [restrict,hj] using congrFun h j

variable [Fintype I]

theorem uniform_equiv (e : Word I ≃ Word I) (f : Word I → ℝ) :
    (fair I).mean (fun x ↦ f (e x)) = (fair I).mean f :=
  e.sum_comp (fun a ↦ (Fintype.card (Word I) : ℝ)⁻¹ * f a)

private def toggle (i : I) : Word I ≃ Word I :=
  let t (x : Word I) := update x i (!(x i))
  have h : Involutive t := fun x ↦ by simp [t]
  ⟨t,t,h,h⟩

theorem fair_pair (i : I) (f : Word I → ℝ) :
    (fair I).mean (fun x ↦ f (update x i true)) +
    (fair I).mean (fun x ↦ f (update x i false)) = 2 * (fair I).mean f := by
  rw [two_mul]
  have h : (fair I).mean (fun x ↦ f x + f (toggle i x)) =
      (fair I).mean f + (fair I).mean f := by rw [Law.add,uniform_equiv]
  rw [← h,← Law.add]
  apply Law.congr
  intro x _
  change _ = f x + f (update x i (!(x i)))
  cases hx : x i
  · rw [Bool.not_false,← hx,update_eq_self,add_comm]
  · rw [Bool.not_true,← hx,update_eq_self]

end TruthMines.AdderCorner
