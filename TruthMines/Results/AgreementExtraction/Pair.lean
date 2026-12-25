module

public import TruthMines.Results.AgreementExtraction.Objects

/-!
# Two calls that change one another's replies
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I : Type} {f : Table P V} {t : Test P V I}

theorem Clean.of_pair {i j : I} (a : t.active = {i,j}) (d : i ≠ j)
    (ij : f (t.call i :: t.init) (t.call j) ≠ f t.init (t.call j))
    (ji : f (t.call j :: t.init) (t.call i) ≠ f t.init (t.call i))
    {h : History P V} {s : Finset I} (c : Clean f t h s) :
    (h = t.init ∧ s = t.active) ∨ (h = t.call i :: t.init ∧ s = {j}) ∨
    (h = t.call j :: t.init ∧ s = {i}) := by
  induction c with
  | init => exact .inl ⟨rfl,rfl⟩
  | @issue h s x _ hx e ih =>
    rcases ih with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [a] at hx ⊢
      rcases mem_insert.mp hx with rfl|hx
      · exact .inr (.inl ⟨rfl,by simp [d]⟩)
      · obtain rfl := mem_singleton.mp hx
        exact .inr (.inr ⟨rfl,by rw [erase_insert_of_ne d, erase_singleton]; rfl⟩)
    · obtain rfl := mem_singleton.mp hx
      exact (ij e).elim
    · obtain rfl := mem_singleton.mp hx
      exact (ji e).elim

theorem pair_test {h : History P V} {x y : P × V} (ne : x.1 ≠ y.1)
    (xy : f (x :: h) y ≠ f h y) (yx : f (y :: h) x ≠ f h x)
    {i j : I} (d : i ≠ j) : ∃ t : Test P V I, t.init = h ∧ Blocked f t := by
  let c := fun p : I => if p = i then x else y
  let t : Test P V I := ⟨h,{i,j},c,by
    intro a ha b hb hab
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | rfl | (simp [c,d.symm] at hab; exact (ne hab).elim) |
        (simp [c,d.symm] at hab; exact (ne hab.symm).elim)⟩
  refine ⟨t,rfl,fun z hit => ?_⟩
  have ha : t.active = {i,j} := rfl
  have hi : t.call i = x := by simp [t,c]
  have hj : t.call j = y := by simp [t,c,d.symm]
  have ini : t.init = h := rfl
  rcases hit.of_pair ha d (by rwa [hi,hj,ini]) (by rwa [hi,hj,ini]) with
    ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact insert_ne_empty i {j} (e.trans ha).symm
  · exact singleton_ne_empty _ e.symm
  · exact singleton_ne_empty _ e.symm

end TruthMines.Results.AgreementExtraction
