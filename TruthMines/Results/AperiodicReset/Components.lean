module

public import TruthMines.Results.AperiodicReset.Sources

/-!
# Quotient by the weak components of the orientation

An input word maps a component into a component. The vertices in one
fiber of the projection form a linked set, including after any word.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset.Orientation

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {G : Orientation A}
    {S : Finset Q}

def components (G : Orientation A) : Setoid Q :=
  ⟨Relation.EqvGen G.edge,Relation.EqvGen.is_equivalence _⟩

abbrev Blocks (G : Orientation A) := Quotient G.components

def proj (G : Orientation A) : Q → G.Blocks := Quotient.mk G.components

omit [DecidableEq Q] in
lemma onto (G : Orientation A) : Function.Surjective G.proj := Quotient.mk_surjective

omit [DecidableEq Q] in
lemma same {x y : Q} (h : G.edge x y) : G.proj x = G.proj y :=
  Quotient.sound (s := G.components) (.rel x y h)

omit [DecidableEq Q] in
lemma preserve (G : Orientation A) (a : α) (x y : Q)
    (h : Relation.EqvGen G.edge x y) :
    G.proj (A.step x a) = G.proj (A.step y a) := by
  induction h with
  | rel x y he =>
    rcases G.stable he [a] with hh|hh
    · exact congrArg G.proj hh
    exact same hh
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

def factor (G : Orientation A) : Automaton G.Blocks α where
  step b a := Quotient.lift (s := G.components) (fun x => G.proj (A.step x a))
    (preserve G a) b

omit [DecidableEq Q] in
lemma project (G : Orientation A) (x : Q) (w : List α) :
    G.proj (A.eval x w) = G.factor.eval (G.proj x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (A.step x a)

omit [DecidableEq Q] in
lemma connected (G : Orientation A) (hc : A.IsStronglyConnected) :
    G.factor.IsStronglyConnected := by
  intro b c
  obtain ⟨x,rfl⟩ := G.onto b
  obtain ⟨y,rfl⟩ := G.onto c
  obtain ⟨w,hw⟩ := hc x y
  exact ⟨w,by rw [← project, hw]⟩

omit [DecidableEq Q] in
private lemma constant (P : Q → Prop) (h : ∀ x y, G.edge x y → (P x ↔ P y)) {x y : Q}
    (he : G.proj x = G.proj y) : P x ↔ P y := by
  have hh : Relation.EqvGen G.edge x y := Quotient.exact (s := G.components) he
  clear he
  induction hh with
  | rel x y hx => exact h x y hx
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

variable [Fintype Q] [DecidableEq G.Blocks]

def fiber (G : Orientation A) [DecidableEq G.Blocks] (b : G.Blocks) :=
  univ.filter fun x => G.proj x = b

omit [DecidableEq Q] in
lemma mem_fiber {x : Q} {b : G.Blocks} : x ∈ G.fiber b ↔ G.proj x = b := by simp [fiber]

lemma linked (G : Orientation A) [DecidableEq G.Blocks] (b : G.Blocks) :
    G.Linked (G.fiber b) := by
  intro w hw x hx
  by_contra! hn
  let P (p : Q) := G.proj p = b ∧ A.eval p w = x
  have h (p q : Q) (he : G.edge p q) : P p ↔ P q := by
    have hh := same he
    rcases G.stable he w with h|h
    · simp [P,h,hh]
    constructor
    · rintro ⟨hp,hp'⟩
      have hm : A.eval q w ∈ A.image (G.fiber b) w := A.mem_image.mpr ⟨q,mem_fiber.mpr (hh.symm.trans hp),rfl⟩
      exact ((hn _ hm).1 (hp' ▸ h)).elim
    rintro ⟨hq,hq'⟩
    have hm : A.eval p w ∈ A.image (G.fiber b) w := A.mem_image.mpr ⟨p,mem_fiber.mpr (hh.trans hq),rfl⟩
    exact ((hn _ hm).2 (hq' ▸ h)).elim
  obtain ⟨p,hp,rfl⟩ := A.mem_image.mp hx
  have he (y) (hy : y ∈ A.image (G.fiber b) w) : y = A.eval p w := by
    obtain ⟨q,hq,rfl⟩ := A.mem_image.mp hy
    have hx := mem_fiber.mp hp
    exact ((constant P h (hx.trans (mem_fiber.mp hq).symm)).mp ⟨hx,rfl⟩).2
  exact (not_le_of_gt hw) (card_le_one.mpr fun y hy z hz => (he _ hy).trans (he _ hz).symm)

end TruthMines.Results.AperiodicReset.Orientation
