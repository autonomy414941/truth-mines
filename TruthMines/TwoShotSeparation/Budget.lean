module

public import TruthMines.TwoShotSeparation.Bank

/-!
# A pathwise bound on each physical instance
-/

@[expose] public section

namespace TruthMines.TwoShot.Separation

open Function
open scoped Classical

variable {P : Type}

namespace Bank

structure Cost (x : Code P) (n : ℕ) (quota : Id P → ℕ) (R : P → Prop) : Prop where
  plain : Ordinary x
  short : x.Short n
  shots : ∀ i : Id P, x.Limit i (quota i)
  uses : x.Uses tag R

variable {x : Code P} {n m : ℕ} {u v : Id P → ℕ} {R S : P → Prop}

theorem Cost.ret (b : Bool) : Cost (.done b) n u R :=
  ⟨trivial,trivial,fun _ => trivial,trivial⟩

theorem Cost.step {a : Cmd P} {f : a.Result → Code P}
    (ho : OrdinaryCall a) (ht : ∀ j, tag a = some j → R j)
    (h : ∀ r, Cost (f r) m v R)
    (hn : m < n) (hq : ∀ i, v i + a.cost i ≤ u i) :
    Cost (.ask a f) n u R :=
  ⟨⟨ho,fun r => (h r).plain⟩,⟨m,hn,fun r => (h r).short⟩,
    fun i => ⟨v i,hq _,fun r => (h r).shots _⟩,ht,fun r => (h r).uses⟩

theorem ordinary_bind {g : Bool → Code P} (h : Ordinary x) (hg : ∀ d, Ordinary (g d)) :
    Ordinary (x.bind g) := by
  induction x with
  | done => exact hg _
  | ask _ _ ih => exact ⟨h.1,fun r => ih r (h.2 r)⟩

theorem Cost.bind {g : Bool → Code P} (h : Cost x n u R)
    (hg : ∀ d, Cost (g d) m v S) :
    Cost (x.bind g) (n+m) (fun i => u i + v i) (fun i => R i ∨ S i) :=
  ⟨ordinary_bind h.plain (fun d => (hg d).plain),
    h.short.bind (fun d => (hg d).short),fun i => (h.shots i).bind (fun d => (hg d).shots i),
    (h.uses.weaken (S := fun i => R i ∨ S i) (fun _ => Or.inl)).bind
      (fun d => (hg d).uses.weaken (fun _ => Or.inr))⟩

theorem Cost.mono (h : Cost x n u R) (hn : n ≤ m) (hv : ∀ i, u i ≤ v i)
    (hs : ∀ i, R i → S i) : Cost x m v S :=
  ⟨h.plain,h.short.mono hn,fun i => (h.shots i).mono (hv i),h.uses.weaken hs⟩

noncomputable def pollLimit (c : P) (l : List P) (j : Id P) : ℕ :=
  if ∃ i ∈ l, j = .inr (c,i) then 1 else 0

def atLevel (c : P) (i : P) : Prop := i = c

theorem poll_cost (c p : P) {l : List P} (hl : l.Nodup) :
    Cost (poll c p l) l.length (pollLimit c l) (atLevel c) := by
  induction l with
  | nil => exact Cost.ret _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hu (j : Id P) : pollLimit c l j + (vote c i (team c p)).cost j ≤
        pollLimit c (i :: l) j := by
      rw [cost_vote]
      by_cases hj : j = .inr (c,i)
      · subst j; simp [pollLimit,hi]
      · simp [pollLimit,hj]
    rw [poll]
    split
    · refine Cost.step (m := l.length) (v := pollLimit c l) trivial
        (by simp [tag,vote,level,atLevel]) ?_ (by simp) hu
      intro r
      exact ((ih hl).bind (v := fun _ => 0) (m := 0) (S := fun _ => False)
        (fun _ => Cost.ret _)).mono le_rfl (fun _ => le_rfl) (by simp)
    · exact (ih hl).mono (by simp) (fun j => (Nat.le_add_right _ _).trans (hu j)) (fun _ => id)

noncomputable def roundLimit (c : P) (j : Id P) := if level j = c then 2 else 0

theorem round_cost (c : P) {l : List P} (p : P) (d : Bool) (hl : l.Nodup) :
    Cost (round c l p d) (l.length+4) (roundLimit c) (atLevel c) := by
  let tail : Id P → ℕ := fun j => if j = .inl c then 1 else 0
  unfold round
  refine Cost.step (m := l.length+3) (v := roundLimit c) trivial
    (by simp [put,tag,atLevel]) ?_ (Nat.lt_succ_self _) (by simp [put,Call.cost])
  intro _
  refine Cost.step (m := l.length+2) (v := fun j => pollLimit c l j + tail j) trivial
    (by simp [act,tag,level,atLevel]) ?_ (Nat.lt_succ_self _) ?_
  · intro _
    apply Cost.mono (n := l.length+2) (u := fun j => pollLimit c l j + tail j)
      (R := fun j => atLevel c j ∨ atLevel c j) _ le_rfl (fun _ => le_rfl) (by simp)
    refine (poll_cost c p hl).bind ?_
    intro b
    refine Cost.step (m := 1) (v := fun _ => 0) trivial
      (by simp [act,tag,level,atLevel]) ?_ (by decide) (by simp [cost_act,tail])
    intro _
    exact Cost.step (v := fun _ => 0) (m := 0) trivial (by simp [tag])
      (fun _ => Cost.ret _) (by decide) (by simp [Call.cost])
  · intro j
    rw [cost_act]
    cases j with
    | inl a => by_cases h : a = c <;> simp [h,tail,pollLimit,roundLimit,level]
    | inr y =>
      obtain ⟨a,b⟩ := y
      by_cases h : a = c <;> simp [h,tail,pollLimit,roundLimit,level]
      split <;> decide

noncomputable def quota (l : List P) (j : Id P) := if level j ∈ l then 2 else 0

def steps : List P → ℕ
  | [] => 0
  | _ :: l => steps l + (l.length+4)

theorem run_cost (p : P) (v : Bool) {l : List P} (hl : l.Nodup) :
    Cost (run p v l) (steps l) (quota l) (· ∈ l) := by
  induction l with
  | nil => exact Cost.ret _
  | cons c l ih =>
    obtain ⟨hc,hl⟩ := List.nodup_cons.mp hl
    have hh : Cost (if p = c then (Tree.done v : Code P) else run p v l)
        (steps l) (quota l) (· ∈ l) := by
      split
      · exact Cost.ret _
      · exact ih hl
    rw [run,steps]
    refine (hh.bind (fun d => round_cost c p d hl)).mono le_rfl ?_ (by simp [atLevel,or_comm])
    intro j
    by_cases h : level j = c
    · simp [quota,roundLimit,h,hc]
    · simp [quota,roundLimit,h]

end Bank

end TruthMines.TwoShot.Separation
