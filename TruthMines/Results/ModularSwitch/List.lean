module

public import TruthMines.Results.ModularSwitch.Filtration

/-!
# Finite linear combinations of a prescribed family of functions
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {Ω K ι κ : Type} [Field K]

/-- A finite linear combination of members of a specified list,
with labels drawn from S. -/
inductive InList (a : ι → Ω → K) (S : Finset ι) : (Ω → K) → Prop
  | empty : InList a S (fun _ => 0)
  | gen (i : ι) (hi : i ∈ S) : InList a S (a i)
  | add {f g} (hf : InList a S f) (hg : InList a S g) : InList a S (fun x => f x + g x)
  | scale (c : K) {f} (hf : InList a S f) : InList a S (fun x => c * f x)

namespace InList

variable {a : ι → Ω → K} {b : κ → Ω → K} {S T : Finset ι} {U : Finset κ}
  {f g : Ω → K}

theorem lift (hf : InList a S f) (h : ∀ i ∈ S, InList b U (a i)) : InList b U f := by
  induction hf with
  | empty => exact .empty
  | gen i hi => exact h i hi
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale c _ h₁ => exact .scale c h₁

theorem mono (hf : InList a S f) (h : S ⊆ T) : InList a T f :=
  hf.lift fun i hi => .gen i (h hi)

theorem sum {J : Type} {s : Finset J} {F : J → Ω → K} (h : ∀ j ∈ s, InList a S (F j)) :
    InList a S (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (InList.empty (a := a) (S := S))
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact .add (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mul_left (hg : InList a S g)
    (h : ∀ i ∈ S, InList b U (fun x => f x * a i x)) :
    InList b U (fun x => f x * g x) := by
  induction hg with
  | empty => simp only [mul_zero]; exact .empty
  | gen i hi => exact h i hi
  | add _ _ h₁ h₂ => simp only [mul_add]; exact .add h₁ h₂
  | scale c _ h₁ =>
    simp only [mul_left_comm (f _) c]
    exact .scale c h₁

theorem mul (hf : InList a S f) (hg : InList a T g)
    (h : ∀ i ∈ S, ∀ j ∈ T, InList b U (fun x => a i x * a j x)) :
    InList b U (fun x => f x * g x) := by
  induction hf with
  | empty => simp only [zero_mul]; exact .empty
  | gen i hi => exact hg.mul_left (h i hi)
  | add _ _ h₁ h₂ => simp only [add_mul]; exact .add h₁ h₂
  | scale c _ h₁ =>
    simp only [mul_assoc]
    exact .scale c h₁

end InList


end TruthMines.Results.ModularSwitch
