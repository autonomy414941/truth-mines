-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Gap

/-!
# Canonical advice

Greedy prefix decisions are used here only as a mathematical definition,
without claiming they are computable in deterministic polynomial time.
Their graph belongs to PH.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

theorem PH.congr {L K : Lang X} (h : PH A X L) (e : ∀ n x, L n x ↔ K n x) : PH A X K :=
  (show L = K from funext fun n => funext fun x => propext (e n x)) ▸ h

theorem PH.comp {L : Lang Y} {f : Map X Y} (h : PH A Y L) (g : Poly A X Y f) :
    PH A X (fun n x => L n (f n x)) := by
  induction h generalizing X with
  | basic b => exact .basic (b.comp g)
  | neg _ i => exact .neg (i g)
  | @ex U V R _ i =>
    have a := i (X := X ⊗ₛ V) (.pair g.lift (.snd .arg))
    exact .ex a

theorem PH.lift {L : Lang X} (h : PH A X L) :
    PH A (X ⊗ₛ Y) (fun n x => L n x.1) := h.comp (.fst .arg)

theorem PH.pull {L : Lang Y} (h : PH A Y L) :
    PH A (X ⊗ₛ Y) (fun n x => L n x.2) := h.comp (.snd .arg)

private theorem combine {L K : Lang X} (h : PH A X L) (g : PH A X K) :
    PH A X (fun n x => L n x ∧ K n x) ∧ PH A X (fun n x => L n x ∨ K n x) := by
  induction h with
  | basic b =>
    induction g with
    | basic c => exact ⟨.basic (b.both c),.basic (b.either c)⟩
    | neg _ i =>
      have u := i b.neg
      exact ⟨u.2.neg.congr (fun _ _ => by unfold compl; tauto),
        u.1.neg.congr (fun _ _ => by unfold compl; tauto)⟩
    | @ex U V R _ i =>
      have u := i b.lift
      exact ⟨u.1.ex.congr (fun _ _ => by unfold project; simp),
        u.2.ex.congr (fun _ _ => by unfold project; simp [exists_or])⟩
  | neg _ i =>
    have u := i g.neg
    exact ⟨u.2.neg.congr (fun _ _ => by unfold compl; tauto),
      u.1.neg.congr (fun _ _ => by unfold compl; tauto)⟩
  | ex _ i =>
    have u := i g.lift
    exact ⟨u.1.ex.congr (fun _ _ => by unfold project; simp),
      u.2.ex.congr (fun _ _ => by unfold project; simp [exists_or])⟩

theorem PH.both {L K : Lang X} (h : PH A X L) (g : PH A X K) :
    PH A X (fun n x => L n x ∧ K n x) := (combine h g).1

theorem PH.either {L K : Lang X} (h : PH A X L) (g : PH A X K) :
    PH A X (fun n x => L n x ∨ K n x) := (combine h g).2

theorem PH.iff {L K : Lang X} (h : PH A X L) (g : PH A X K) :
    PH A X (fun n x => (L n x ↔ K n x)) :=
  ((h.both g).either (h.neg.both g.neg)).congr (fun _ _ => by unfold compl; tauto)

theorem PH.all {L : Lang (X ⊗ₛ Y)} (h : PH A (X ⊗ₛ Y) L) :
    PH A X (fun n x => ∀ y : El Y n, L n (x,y)) :=
  h.neg.ex.neg.congr (fun _ _ => by simp [compl, project])

theorem PH.extend {v : Lang (X ⊗ₛ bits p)} (h : PH A (X ⊗ₛ bits p) v) :
    PH A (Ask X p) (extend v) := by
  let Y := Ask X p ⊗ₛ bits p
  have a : Poly A Y (.idx p) (fun _ t => t.1.2.1) := .fst (.snd (.fst .arg))
  have b : Poly A Y (bits p) (fun _ t => t.2) := .snd .arg
  have c : Poly A Y (bits p) (fun _ t => t.1.2.2) := .snd (.snd (.fst .arg))
  exact .ex ((h.comp (.pair (.fst (.fst .arg)) b)).both
    (.basic (.both (.get b a) (.eq (b.cut a) (c.cut a)))))

/-- The answer vector is uniquely determined by local consistency. -/
theorem answers_unique {F : Lang (Ask X p)} {n} {x : El X n} {a : Tape p n}
    (h : ∀ i : Ix p n, a i ↔ F n (prompt x a i)) : a = answers F n x := by
  have inv (k : ℕ) : ∀ i : Ix p n, i.val < k → a i = answers F n x i := by
    induction k with
    | zero => exact fun _ e => False.elim (Nat.not_lt_zero _ e)
    | succ k ih =>
      intro i hi
      have e : cut a i = cut (answers F n x) i :=
        cut_agree.mpr (fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))
      apply propext
      rw [h i,answers_eq F n x i]
      simp only [prompt, e]
  exact funext fun i => inv _ i i.isLt

theorem PH.select {B : Lang X} (hb : PH A X B) :
    ∃ β : Lang (.idx X.width), PH A (.idx X.width) β ∧
      ∀ n, (∃ x, B n x) → B n (unpack X n (β n)) := by
  let q := X.width
  let F : Lang (.unit ⊗ₛ bits q) := fun n t => B n (unpack X n t.2)
  have hF : PH A _ F := hb.comp (.decode X (.snd .arg))
  let β : Lang (.idx q) := fun n i => answers (OneQuery.extend F) n () i
  let G : Lang (bits q) := fun n a =>
    ∀ i : Ix q n, a i ↔ OneQuery.extend F n (prompt () a i)
  have hG : PH A _ G := by
    let D := bits q ⊗ₛ .idx q
    have a : P A D (fun _ t => t.1 t.2) := .get (.fst .arg) (.snd .arg)
    have b : Poly A D (Ask .unit q) (fun _ t => prompt () t.1 t.2) :=
      .prompt .unit (.fst .arg) (.snd .arg)
    exact ((PH.basic a).iff (hF.extend.comp b)).all
  have read : P A (.idx q ⊗ₛ bits q) (fun _ t => t.2 t.1) :=
    .get (.snd .arg) (.fst .arg)
  refine ⟨β, (hG.pull.both (.basic read)).ex.congr ?_, ?_⟩
  · intro n i
    constructor
    · rintro ⟨a,ha,hi⟩
      rw [answers_unique (F := OneQuery.extend F) (x := ()) ha] at hi
      exact hi
    · intro hi
      exact ⟨answers (OneQuery.extend F) n (),answers_eq (OneQuery.extend F) n (),hi⟩
  · rintro n ⟨x,b⟩
    have e : project F n () := ⟨pack X n x, by simpa [F] using b⟩
    exact recover e (answers_eq (OneQuery.extend F) n ())

/-- A polynomial row contains both a presence flag and, when present,
one member of B at this scale. -/
def choiceShape (X : Shape) := Shape.bit ⊗ₛ X

theorem PH.flag {B : Lang X} (hb : PH A X B) :
    ∃ β : Lang (.idx (choiceShape X).width), PH A _ β ∧
      ∀ n, let t := unpack (choiceShape X) n (β n)
           (t.1 ∧ B n t.2) ∨ (¬t.1 ∧ ¬∃ x, B n x) := by
  let D := choiceShape X
  let F : Lang D := fun n t => (t.1 ∧ B n t.2) ∨ (¬t.1 ∧ ¬∃ x, B n x)
  have a : P A D (fun _ t => t.1) := .fst .arg
  have d : PH A D (fun n _ => ∃ x, B n x) := (hb.pull (X := D)).ex
  have hF : PH A D F := ((PH.basic a).both hb.pull).either ((PH.basic a.neg).both d.neg)
  obtain ⟨β,h,g⟩ := hF.select
  refine ⟨β,h,fun n => g n ?_⟩
  by_cases e : ∃ x, B n x
  · obtain ⟨x,b⟩ := e
    exact ⟨(True,x),.inl ⟨trivial,b⟩⟩
  · exact ⟨(False,blank X n),.inr ⟨id,e⟩⟩

end
end TruthMines.Results.OneQuery
