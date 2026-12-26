module

public import TruthMines.Results.BlackwellSharp.Signals

/-!
# A private action at a hidden index

The left has a tape at every possible index. The right knows its own
index and only the corresponding tape. The left can specify an action
for each index, revealing just the selected one to the right. Disclose
the whole vector after adding one independent tape letter to each
entry. Each resulting fibre is equivalent to the claimed source with
one fewer tape letter.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

abbrev SourceKeys (T R J : Type) := (J → T) × R

variable {T R J I K S A : Type}

def pick (j : R → J) (w : SourceKeys T R J) := (w.2, w.1 (j w.2))

theorem keys_joint (j : R → J) : Joint (Prod.fst : SourceKeys T R J → _) (pick j) :=
  by
    intro w v h
    obtain ⟨hl,hr⟩ := Prod.mk.inj (show (w.1,pick j w) = (v.1,pick j v) from h)
    exact Prod.ext hl (show w.2 = v.2 from (Prod.mk.inj hr).1)

abbrev Stage (T S R J : Type) := (J → T) × S × R

def row (w : Stage T S R J) := (w.1,w.2.1)

def col (j : R → J) (f : S → J → A) (w : Stage T S R J) :=
  (w.2.2, w.1 (j w.2.2), f w.2.1 (j w.2.2))

variable [Fintype R] [Fintype J] [DecidableEq J] [Fintype T]
  {Z : Ticket} {P : Point} {t : ℝ} {j : R → J}

def Available (Z : Ticket) (P : Point) (T : Type) [Fintype T] (j : R → J) (t : ℝ) :=
  Use Z P (Prod.fst : SourceKeys T R J → _) (pick j) t

theorem Available.zero [Nonempty R] (Z : Ticket) (P : Point) (T : Type)
    [Fintype T] [Nonempty T] (j : R → J) : Available Z P T j 0 :=
  Use.zero _ _ (keys_joint j)

theorem Available.thin [Nonempty T] [Nonempty R] {u : ℝ} (h : Available Z P T j t)
    (hu : 0 ≤ u) (ht : u ≤ t) : Available Z P T j u :=
  Use.thin h (keys_joint j) hu ht

theorem Available.noise [Nonempty T] [Nonempty R] [Fintype I] [Nonempty I]
    (h : Available Z P T (forget I j) t) : Available Z P T j t := by
  apply Use.unmarkR (Γ := I)
  let e : (SourceKeys T R J × I) ≃ SourceKeys T (R × I) J := Equiv.prodAssoc _ _ _
  apply Use.relabel h (e := e) (fun _ _ ↦ Iff.rfl)
  rintro ⟨⟨a,r⟩,i⟩ ⟨⟨b,s⟩,k⟩
  simp [pick,e,mark,forget,Prod.map,and_assoc,and_comm]

namespace Sealed

variable [AddCommGroup K] {n : ℕ} (j : R → J) (f : S → J → A) (c : A → K)

def tell (v : SourceKeys (Word K (n+1)) R J × S) (i : J) : K :=
  v.1.1 i 0 + c (f v.2 i)

private def install (m : J → K) (w : Stage (Word K n) S R J) :
    SourceKeys (Word K (n+1)) R J × S :=
  ((fun i ↦ Fin.cons (m i - c (f w.2.1 i)) (w.1 i),w.2.2),w.2.1)

private def fibre (m : J → K) :
    Stage (Word K n) S R J ≃
      {v : SourceKeys (Word K (n+1)) R J × S // tell f c v = m} where
  toFun w := ⟨install f c m w,by funext i; simp [tell,install]⟩
  invFun v := (fun i a ↦ v.val.1.1 i a.succ,v.val.2,v.val.1.2)
  left_inv w := by ext <;> simp [install]
  right_inv v := by
    refine Subtype.ext (Prod.ext (Prod.ext (funext fun i ↦ funext fun a ↦ ?_) rfl) rfl)
    cases a using Fin.cases with
    | zero =>
      have he := congrFun v.property i
      simp [install,← he,tell]
    | succ a => simp [install]

omit [Fintype R] [Fintype J] [DecidableEq J] in
private theorem left_view (m : J → K) : Same (fibre (n := n) (R := R) f c m) row
    (piece (tell f c) m (mark S Prod.fst)) := by
  rintro ⟨a,s,r⟩ ⟨b,t,u⟩
  change (a,s) = (b,t) ↔
    ((fun i ↦ Fin.cons (m i - c (f s i)) (a i) : J → Word K (n+1)),s) =
    ((fun i ↦ Fin.cons (m i - c (f t i)) (b i) : J → Word K (n+1)),t)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨funext fun i ↦ funext fun l ↦ by
      simpa using congrFun (congrFun h i) l.succ,rfl⟩

omit [Fintype R] [Fintype J] [DecidableEq J] in
private theorem right_view (hc : Function.Injective c) (m : J → K) :
    Same (fibre (n := n) f c m) (col j f)
      (piece (tell f c) m (forget S (pick j))) := by
  rintro ⟨a,s,r⟩ ⟨b,t,u⟩
  change (r,a (j r),f s (j r)) = (u,b (j u),f t (j u)) ↔
    (r,(Fin.cons (m (j r) - c (f s (j r))) (a (j r)) : Word K (n+1))) =
    (u,Fin.cons (m (j u) - c (f t (j u))) (b (j u)))
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,h₁,h₂⟩
    rw [h₁,h₂]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,funext fun i ↦ by simpa using congrFun h i.succ,
      hc (by simpa using congrFun h 0)⟩

theorem use [Fintype K] [Fintype S] [Nonempty R] [Nonempty S] (hc : Function.Injective c)
    (h : Use Z P (row (T := Word K n)) (col j f) t) :
    Available Z P (Word K (n+1)) j t := by
  apply Use.unmark (Γ := S)
  apply left_same (f := tell f c)
  · rintro ⟨⟨a,r⟩,s⟩ ⟨⟨b,u⟩,v⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,s) = (b,v) from he)
    rfl
  · intro m hm
    exact Use.inst (h.relabel (left_view f c m).symm (right_view j f c hc m).symm)

end Sealed

end TruthMines.BMC.Corner.Sharp
