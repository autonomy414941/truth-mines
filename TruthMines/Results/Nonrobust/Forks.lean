module

public import TruthMines.Results.Nonrobust.Races

/-!
# A common address even with different tests for different pairs
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}
variable {D : Type} {t : Actor → D}

def Posed (x : Run K I R V) (p : Actor) (g : Call Actor (hom K I R V)) :=
  ∃ f, x.pc p = .ask g f

structure SameStart (x y : Run K I R V) : Prop where
  call : ∀ p g, Posed x p g → Posed y p g
  state : ∀ p j o, Posed x p (.use j o) → get y j = get x j

structure Fork (x : Run K I R V) (t : Actor → D) : Prop where
  active : ∀ p, ∃ g, Posed x p g
  varies : ∃ p q, t p ≠ t q
  test : ∀ p q, t p ≠ t q → ∃ (y : Run K I R V) (n : ℕ),
    y.Bound n ∧ SameStart x y ∧ Apart (y.move p) (y.move q)

theorem split_fork {u : Actor → Bool} (h : x.Split u) (hx : x.Bound n) : Fork x u := by
  refine ⟨h.active,⟨normal,h.opponent normal⟩,fun p q ne => ?_⟩
  exact ⟨x,n,hx,⟨fun _ _ => id,fun _ _ _ _ => rfl⟩,fun d a b =>
    ne ((h.fixed p d a).symm.trans (h.fixed q d b))⟩

namespace Fork
variable (h : Fork x t)
include h

theorem opponent (p : Actor) : ∃ q, t p ≠ t q := by
  obtain ⟨a,b,ne⟩ := h.varies
  by_cases e : t p = t a
  · exact ⟨b,e.symm ▸ ne⟩
  · exact ⟨a,e⟩

theorem address : ∃ i : I, ∀ p, ∃ o, Posed x p (.use i o) := by
  choose g hg using h.active
  have cmp (i j : Actor) (ne : t i ≠ t j) :
      (g i).genuine i ∧ (g j).genuine j ∧ (g i).target = (g j).target ∧ (g i).target ≠ none := by
    obtain ⟨y,n,hy,hs,bad⟩ := h.test i j ne
    obtain ⟨f,hf⟩ := hs.call i _ (hg i)
    obtain ⟨f',hf'⟩ := hs.call j _ (hg j)
    exact apart_target hy hf hf' (ne_of_apply_ne _ ne) bad
  obtain ⟨a,b,ne⟩ := h.varies
  have eq (j : Actor) :
      (g j).genuine j ∧ (g j).target = (g a).target ∧ (g j).target ≠ none := by
    by_cases hj : t j = t a
    · have h₁ := cmp j b (hj.symm ▸ ne)
      have h₂ := cmp b a ne.symm
      exact ⟨h₁.1,h₁.2.2.1.trans h₂.2.2.1,h₁.2.2.2⟩
    · exact ⟨(cmp j a hj).1,(cmp j a hj).2.2⟩
  cases e : (g a).target with
  | none => exact ((eq a).2.2 e).elim
  | some addr =>
    cases addr with
    | inl j =>
      have u := (eq j).1
      have v := (eq j).2.1.trans e
      generalize g j = w at u v
      cases w <;> simp [Call.target,Call.genuine] at u v
      exact (u v.symm).elim
    | inr i =>
      refine ⟨i,fun j => ?_⟩
      have hj := hg j
      have he := (eq j).2.1.trans e
      generalize g j = w at he hj
      cases w <;> simp [Call.target] at he
      subst i
      exact ⟨_,hj⟩

theorem marks : ∃ (i : I) (a : Actor → Actor),
    get x i = .fresh ∧ ∀ p, Posed x p (.use i (.mark (a p))) := by
  obtain ⟨i,hi⟩ := h.address
  choose o ho using hi
  have obs (p : Actor) : get x i = .fresh ∧ IsMark (o p) := by
    obtain ⟨q,ne⟩ := h.opponent p
    obtain ⟨y,n,hy,hs,bad⟩ := h.test p q ne
    obtain ⟨f,hf⟩ := hs.call p _ (ho p)
    obtain ⟨g,hg⟩ := hs.call q _ (ho q)
    rw [← hs.state p _ _ (ho p)]
    exact fresh_marks hf hg (ne_of_apply_ne _ ne) hy bad
  choose a ha using fun p => (obs p).2
  exact ⟨i,a,(obs normal).1,fun p => by rw [←ha p]; exact ho p⟩

end Fork

end TruthMines.Results.Nonrobust
