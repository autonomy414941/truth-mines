module

public import TruthMines.Results.FivePorts.Keeper

/-!
# Enumerating the indistinguishability constraints
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

def count (q : Hands) := (q .main).length + (q .one).length + (q .two).length

def choose (q : Hands) (i : Actor) (f : Name → Hands → Prop) : Prop :=
  match q i with
  | [] => False
  | x :: u => f x (fun j => if j = i then u else q j)

/-- Empty hands contribute no branch. Pruning them here substantially
reduces the formulas to be checked. -/
def branches (q : Hands) (f : Actor → Prop) : Prop :=
  match q .main, q .one, q .two with
  | [], [], [] => False
  | _::_, [], [] => f .main
  | [], _::_, [] => f .one
  | [], [], _::_ => f .two
  | _::_, _::_, [] => f .main ∨ f .one
  | _::_, [], _::_ => f .main ∨ f .two
  | [], _::_, _::_ => f .one ∨ f .two
  | _::_, _::_, _::_ => f .main ∨ f .one ∨ f .two

theorem branch (q : Hands) (i : Actor) (x : Name) (f : Actor → Prop) (h : f i) :
    branches (put i x q) f := by
  cases i <;> simp only [branches,put] <;> split <;> simp_all

/-- Disjoin the three possibilities for the next operation.
The continuation receives the local reply sequences. -/
def tree (r : Rule) : ℕ → Word → Hands → (Hands → Prop) → Prop
  | 0, _, _, f => f empty
  | n+1, p, q, f =>
    let step := fun i => choose q i (fun x u =>
      tree r n (x :: p) u (fun v => f (put i (r (x :: p)) v)))
    branches q step

def search (r : Rule) (p : Word) (q : Hands) := tree r (count q) p q

theorem count_put (q : Hands) (i : Actor) (x : Name) :
    count (put i x q) = count q + 1 := by
  cases i <;> simp [count,put] <;> omega

theorem choose_put (q : Hands) (i : Actor) (x : Name) (f : Name → Hands → Prop) :
    choose (put i x q) i f ↔ f x q := by
  simp [choose,put]
  have h : (fun j => if j = i then q i else if j = i then x :: q i else q j) = q := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [h]

variable {r : Rule} {p e : Word} {q v : Hands}

theorem Play.search (h : Play r p q v e) (f : Hands → Prop) (hfv : f v) :
    FivePorts.search r p q f := by
  induction h generalizing f with
  | done => exact hfv
  | @step p u w e i x _ ih =>
    unfold FivePorts.search
    rw [count_put,tree]
    have g := (choose_put u i x fun y a =>
      tree r (count u) (y::p) a (fun z => f (put i (r (y::p)) z))).mpr
      (ih (fun z => f (put i (r (x::p)) z)) hfv)
    exact branch u i x _ g

def same : Word → Word → Prop
  | [], [] => True
  | [a], [b] => a = b
  | a::as, b::bs => a = b ∧ same as bs
  | _, _ => False

theorem same_of_eq {l m : Word} (h : l = m) : same l m := by
  subst m
  induction l with
  | nil => trivial
  | cons _ t ih => cases t with
    | nil => exact rfl
    | cons => exact ⟨rfl,ih⟩

theorem eq_of_same {l m : Word} (h : same l m) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons => exact False.elim h
  | cons a l ih =>
    cases m with
    | nil => cases l <;> exact False.elim h
    | cons b m =>
      cases l <;> cases m
      · exact congrArg (fun x => [x]) h
      all_goals rw [same] at h; rw [h.1,ih h.2]
      all_goals simp

def loses (b : Bool) (x y : Word) : Prop := if b then ¬ same x y else True

def witnessTree (r : Rule) (p : Word) (q : Hands) (w : Word) (b c : Bool) : Prop :=
  search r p (trim q b c) fun u =>
    same (u .main) w ∧ loses b (u .one) (solo r p (q .one)) ∧
                        loses c (u .two) (solo r p (q .two))

def clash (r : Rule) (p : Word) (q : Hands) : Prop :=
  search r p q fun v =>
    let step := witnessTree r p q (v .main)
    same (v .one) (solo r p (q .one)) ∧ same (v .two) (solo r p (q .two)) ∧
      (step false false ∨ step true false ∨
        (if (q .two).isEmpty then False else step false true ∨ step true true))

theorem Success.clash (h : Success r p q) : FivePorts.clash r p q := by
  obtain ⟨v,e,hv,k⟩ := h
  refine hv.search _ ⟨same_of_eq (k .one),same_of_eq (k .two),?_⟩
  obtain ⟨b,c,u,d,hu,eq,w₁,w₂⟩ := k .main
  have g : witnessTree r p q (v .main) b c := by
    refine hu.search _ ⟨same_of_eq eq,?_,?_⟩
    · unfold loses
      split
      · exact fun he => w₁ (by assumption) (eq_of_same he)
      · trivial
    · unfold loses
      split
      · exact fun he => w₂ (by assumption) (eq_of_same he)
      · trivial
  cases c
  · cases b
    · exact .inl g
    · exact .inr (.inl g)
  · right; right
    split
    · next emp =>
      have f := List.isEmpty_iff.mp emp
      apply w₂ rfl
      rw [f]
      exact hu.idle (i := .two) (by simp [trim,hands,f])
    · cases b
      · exact .inl g
      · exact .inr g

end TruthMines.Results.FivePorts
