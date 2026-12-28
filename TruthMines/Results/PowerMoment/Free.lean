module

public import TruthMines.Results.PowerMoment.Samples

/-! # Descent of differential independence through embeddings -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E E' β : Type} [Field E] [CharZero E] [Field E'] [CharZero E']

def Free (b : β → E) := LinearIndependent E (D ℚ E ∘ b)

def space (b : β → E) := dSpan ℚ (Set.range b)

def extend (b : β → E) (x : E) (i : Option β) := i.elim x b

lemma free_extend {b : β → E} {x : E} :
    Free (extend b x) ↔ Free b ∧ D ℚ E x ∉ space b := by
  unfold Free space
  rw [linearIndependent_option,dSpan_range]
  rfl

lemma Free.comp {γ : Type} {b : β → E} (hb : Free b) (f : γ → β) (hf : Function.Injective f) :
    Free (b ∘ f) := LinearIndependent.comp hb f hf

lemma free_map (f : E →ₐ[ℚ] E') (b : β → E) : Free (f ∘ b) ↔ Free b := by
  unfold Free
  rw [← ai_iff_li_differential, ← ai_iff_li_differential]
  exact ⟨AlgebraicIndependent.of_comp f,fun h => h.map' f.injective⟩

lemma space_map (f : E →ₐ[ℚ] E') {b : β → E} (hb : Free b) (x : E) :
    D ℚ E' (f x) ∈ space (f ∘ b) ↔ D ℚ E x ∈ space b := by
  have he : f ∘ extend b x = extend (f ∘ b) (f x) := by
    funext j
    cases j <;> rfl
  have h := free_map f (extend b x)
  rw [he,free_extend,free_extend,free_map,and_iff_right hb,and_iff_right hb] at h
  exact not_iff_not.mp h

lemma in_space (b : β → E) (i : β) : D ℚ E (b i) ∈ space b :=
  D_mem_dSpan (Set.mem_range_self _)

lemma space_le {b : β → E} {S : Submodule E Ω[E⁄ℚ]} :
    space b ≤ S ↔ ∀ i, D ℚ E (b i) ∈ S := by
  simp [space,dSpan_le]

lemma space_extend (b : β → E) (x : E) :
    space (extend b x) = space b ⊔ Submodule.span E {D ℚ E x} := by
  apply le_antisymm
  · rw [space_le]
    rintro (_|i)
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left (in_space b i)
  · exact sup_le (space_le.mpr fun i => in_space (extend b x) (some i))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (in_space (extend b x) none))

end PowerMoment
