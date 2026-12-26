module

public import TruthMines.Results.FixedOrderBases.Decoding
public import TruthMines.Results.FixedOrderBases.Layers

/-! # Splitting off the special labels of an arbitrary family -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T U G I : Type} [Fintype I]

noncomputable def parts [DecidableEq I] [Fintype U] [AddCommMonoid G] (A : T → U → G) (f : I ↪ T) :=
  outputs (fun x : I → U => ∑ i, A (f i) (x i))

private noncomputable def turn {R : Type} (j : Option R) := Equiv.swap none j

omit [Fintype I] in
private lemma turn_none (j : Option I) : turn j none = j := Equiv.swap_apply_left ..

lemma add_part [DecidableEq I] [Fintype U] [AddCommMonoid G] (A : T → U → G) (f : Option I ↪ T)
    (j : Option I) (u : U) {z : G} (hz : z ∈ parts A ((others j).trans f)) :
    A (f j) u + z ∈ parts A f := by
  obtain ⟨x, rfl⟩ := mem_outputs.mp hz
  let e := turn j
  let v (i : Option I) := (e.symm i).elim u x
  have he (i) : v (e i) = i.elim u x := by simp [v]
  have hj : v j = u := by simpa [e, turn_none] using he none
  refine mem_outputs.mpr ⟨v, ?_⟩
  rw [sum_others j, hj]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg (A (f (others j i))) (he (some i))

lemma parts_reindex [DecidableEq I] [Fintype U] [AddCommMonoid G] {S : Type} [Fintype S] [DecidableEq S]
    (A : T → U → G) (f : I ↪ T) (e : S ≃ I) :
    parts A (e.toEmbedding.trans f) ⊆ parts A f := by
  intro z hz
  obtain ⟨x, rfl⟩ := mem_outputs.mp hz
  refine mem_outputs.mpr ⟨x ∘ e.symm, ?_⟩
  rw [← Equiv.sum_comp e]
  simp

private lemma other_hit {R : Type} (j k : Option R) (hne : k ≠ j) : ∃ a, others j a = k := by
  obtain ⟨_ | a, ha⟩ := (Equiv.swap none j).surjective k
  · rw [Equiv.swap_apply_left] at ha
    exact (hne ha.symm).elim
  · exact ⟨a, ha⟩

omit [Fintype I] in
private theorem all_ordinary (g : I ↪ Bool ⊕ T) (h : ∀ i b, g i ≠ .inl b) :
    ∃ f : I ↪ T, ∀ i, g i = .inr (f i) := by
  have he (i) : ∃ t, g i = .inr t := by
    cases hh : g i with
    | inl b => exact (h i b hh).elim
    | inr t => exact ⟨t, rfl⟩
  choose f hf using he
  exact ⟨⟨f, fun i j he => g.injective (by rw [hf, hf, he])⟩, hf⟩

namespace Codec

variable {J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

def points : Bool ⊕ T → E.U → E.G
  | .inl b, u => E.render (E.special b u)
  | .inr l, u => E.render (E.ordinary l u)

private theorem plain_part [DecidableEq I] (g : I ↪ Bool ⊕ T) (h : ∀ i b, g i ≠ .inl b) :
    ∃ f : I ↪ T, ∀ x, E.plain f x ∈ parts E.points g := by
  obtain ⟨f, hf⟩ := all_ordinary g h
  exact ⟨f, fun x => mem_outputs.mpr ⟨x, by simp [hf, points, plain, arraySum]⟩⟩

private theorem single_part (g : AllRows J ↪ Bool ⊕ T) (j : AllRows J)
    (b : Bool) (hj : g j = .inl b) (h : ∀ i, g i ≠ .inl (!b)) :
    ∃ f : Option J ↪ T, outputs (E.single b f) ⊆ parts E.points g := by
  let p := (others j).trans g
  have hp (i c) : p i ≠ .inl c := by
    by_cases hc : c = b
    · rw [hc, ← hj]
      exact g.injective.ne (others_ne j i)
    · rw [show c = !b by cases b <;> cases c <;> simp_all]
      exact h _
  obtain ⟨f, hf⟩ := E.plain_part p hp
  refine ⟨f, ?_⟩
  intro z hz
  obtain ⟨⟨u, x⟩, rfl⟩ := mem_outputs.mp hz
  have := add_part E.points g j u (hf x)
  rw [hj] at this
  exact this

theorem classify (g : AllRows J ↪ Bool ⊕ T) :
    (∃ f : AllRows J ↪ T, outputs (E.plain f) ⊆ parts E.points g) ∨
    (∃ b f, outputs (E.single b f) ⊆ parts E.points g) ∨
    (∃ f, outputs (E.double f) ⊆ parts E.points g) := by
  by_cases ht : ∃ j, g j = .inl true
  · obtain ⟨j, hj⟩ := ht
    let p := (others j).trans g
    by_cases hf : ∃ k, g k = .inl false
    · obtain ⟨k, hk⟩ := hf
      have hk' : ∃ k, p k = .inl false := by
        have hne : k ≠ j := by rintro rfl; simp [hj] at hk
        obtain ⟨a, ha⟩ := other_hit j k hne
        exact ⟨a, (congrArg g ha).trans hk⟩
      obtain ⟨i, hi⟩ := hk'
      let q := (others i).trans p
      have hq (a b) : q a ≠ .inl b := by
        cases b
        · rw [← hi]; exact p.injective.ne (others_ne i _)
        · rw [← hj]; exact g.injective.ne (others_ne j _)
      obtain ⟨f, h⟩ := E.plain_part q hq
      refine Or.inr (Or.inr ⟨f, ?_⟩)
      intro z hz
      obtain ⟨⟨u, v, x⟩, rfl⟩ := mem_outputs.mp hz
      have H := add_part E.points g j u (add_part E.points p i v (h x))
      rw [hj, hi, ← add_assoc] at H
      exact H
    · exact Or.inr (Or.inl ⟨true, E.single_part g j true hj (not_exists.mp hf)⟩)
  · by_cases hf : ∃ k, g k = .inl false
    · obtain ⟨k, hk⟩ := hf
      exact Or.inr (Or.inl ⟨false, E.single_part g k false hk (not_exists.mp ht)⟩)
    · obtain ⟨f, h⟩ := E.plain_part g (fun i b => by
        cases b
        · exact not_exists.mp hf i
        · exact not_exists.mp ht i)
      refine Or.inl ⟨f, fun z hz => ?_⟩
      obtain ⟨x, rfl⟩ := mem_outputs.mp hz
      exact h x

end Codec

end TruthMines.Results.FixedOrderBases
