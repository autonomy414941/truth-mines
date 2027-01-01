module

public import TruthMines.Results.HyperDeck.Statement
public import TruthMines.Results.AverageTrace.Disk

/-!
# Multilinear degree on a set of surviving indices

An indicator may appear several times, including on different axes of
an array. Products take unions of supports, so the degrees still add
as upper bounds.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {k m : ℕ}

abbrev Signal := Mask → ℂ

def mono (J : Mask) : Signal := fun I => if J ⊆ I then 1 else 0

/-- Linear combinations of squarefree monomials of degree at most k. -/
inductive Low (k : ℕ) : Signal → Prop
  | basis {J : Mask} (h : J.card ≤ k) : Low k (mono J)
  | add {f g : Signal} (hf : Low k f) (hg : Low k g) : Low k (fun I => f I + g I)
  | scale {f : Signal} (z : ℂ) (hf : Low k f) : Low k (fun I => z*f I)

namespace Low

variable {f g : Signal}

lemma const (z : ℂ) : Low k (fun _ => z) := by
  simpa [mono] using scale z (basis (J := ∅) (k := k) (by simp))

lemma bit (i : ℕ) : Low 1 (fun I => if i ∈ I then 1 else 0) := by
  convert basis (J := {i}) (k := 1) (by simp) using 1
  funext I
  simp [mono]

lemma widen (hf : Low k f) (h : k ≤ m) : Low m f := by
  induction hf with
  | basis h' => exact .basis (h'.trans h)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale z _ h₁ => exact .scale z h₁

lemma sub (hf : Low k f) (hg : Low k g) : Low k (fun I => f I - g I) := by
  simpa [sub_eq_add_neg] using hf.add (scale (-1) hg)

lemma mul_basis (hf : Low k f) {J : Mask} (h : J.card ≤ m) :
    Low (k+m) (fun I => f I * mono J I) := by
  induction hf with
  | @basis A h' =>
    convert basis ((card_union_le A J).trans (Nat.add_le_add h' h)) using 1
    funext I
    by_cases hj : J ⊆ I <;> simp [mono,union_subset_iff,hj]
  | add _ _ h₁ h₂ => simpa only [add_mul] using h₁.add h₂
  | scale z _ h₁ => simpa only [mul_assoc] using scale z h₁

lemma mul (hf : Low k f) (hg : Low m g) : Low (k+m) (fun I => f I * g I) := by
  induction hg with
  | basis h => exact hf.mul_basis h
  | add _ _ h₁ h₂ => simpa only [mul_add] using h₁.add h₂
  | scale z _ h₁ => simpa only [mul_left_comm z] using scale z h₁

lemma reflect (hf : Low k f) : Low k (fun I => conj (f I)) := by
  induction hf with
  | basis h =>
    convert basis h using 1
    funext I
    simp [mono,apply_ite]
  | add _ _ h₁ h₂ => simpa using h₁.add h₂
  | scale z _ h₁ => simpa using scale (conj z) h₁

lemma sum {ι : Type} (s : Finset ι) {F : ι → Signal}
    (h : ∀ i ∈ s, Low k (F i)) : Low k (fun I => ∑ i ∈ s, F i I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (k := k) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Low

end

end TruthMines.Results.HyperDeck
