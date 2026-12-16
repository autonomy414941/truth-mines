module

public import TruthMines.TwoShot.Consensus

/-!
# Finite interleavings and exact local traces

For verifying a protocol it is enough to reason about executions in which
all processes have finished. The tape keeps one event per schedule slot,
using an idle slot for a process already done.
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {D E : Type}

structure Tape (P : Type) (K : Kit) where
  len : ℕ
  evt : ℕ → Option (P × Call P K)
  mem : ℕ → Memory P K
  step : ∀ t, t < len → mem (t+1) = match evt t with
    | none => mem t
    | some (p,c) => (c.eval p (mem t)).1

namespace Tape

variable {L : Tape P K} {p : P} {t a b : ℕ}
    {x : Tree P K D} {d : D}

def At (L : Tape P K) (p : P) (t : ℕ) (c : Call P K) : Prop :=
  t < L.len ∧ L.evt t = some (p,c)

def Quiet (L : Tape P K) (p : P) (a b : ℕ) : Prop :=
  ∀ t, a ≤ t → t < b → ∀ c, ¬L.At p t c

noncomputable def answer (L : Tape P K) (p : P) (t : ℕ) (c : Call P K) : c.Result :=
  (c.eval p (L.mem t)).2

inductive Did (L : Tape P K) (p : P) :
    Tree P K D → ℕ → ℕ → D → Prop
  | done {a b : ℕ} (d : D) (hab : a ≤ b) (h : L.Quiet p a b) :
      Did L p (.done d) a b d
  | ask {a b t : ℕ} {c : Call P K} {f : c.Result → Tree P K D} {d : D}
      (hat : a ≤ t) (ht : L.At p t c) (h : L.Quiet p a t)
      (rest : Did L p (f (L.answer p t c)) (t+1) b d) :
      Did L p (.ask c f) a b d

theorem Did.le (h : L.Did p x a b d) : a ≤ b := by
  induction h with
  | done _ h _ => exact h
  | ask _ _ _ _ ih => omega

theorem Did.step {c : Call P K} {f : c.Result → Tree P K D}
    (h : L.Did p (.ask c f) a b d) :
    ∃ t, a ≤ t ∧ t < b ∧ L.At p t c ∧ L.Quiet p a t ∧
       L.Did p (f (L.answer p t c)) (t+1) b d := by
  cases h with
  | ask ha ht h rest => exact ⟨_,ha,rest.le,ht,h,rest⟩

theorem Did.ret {e : D} (h : L.Did p (.done e) a b d) :
    e = d ∧ L.Quiet p a b := by
  cases h with
  | done _ _ h => exact ⟨rfl,h⟩

theorem Did.split {g : D → Tree P K E} {e : E}
    (h : L.Did p (x.bind g) a b e) :
    ∃ d k, L.Did p x a k d ∧ L.Did p (g d) k b e := by
  induction x generalizing a with
  | done d =>
    exact ⟨d,a,.done _ le_rfl (by intro t ht he; omega),h⟩
  | ask c f ih =>
    rw [Tree.bind_ask] at h
    obtain ⟨t,hat,_,ht,hq,h'⟩ := h.step
    obtain ⟨d,k,hk,he⟩ := ih _ h'
    exact ⟨d,k,.ask hat ht hq hk,he⟩

theorem Did.descend (h : L.Did p x (a+1) b d) (hq : L.Quiet p a (a+1)) :
    L.Did p x a b d := by
  have join (t : ℕ) (q : L.Quiet p (a+1) t) : L.Quiet p a t := by
    intro k h1 h2
    by_cases h : k = a
    · exact hq k h1 (by omega)
    · exact q k (by omega) h2
  cases h with
  | done _ _ h => exact .done _ (by omega) (join _ h)
  | ask _ h q r => exact .ask (by omega) h (join _ q) r

end Tape

namespace Config

variable {x : Config P K D} {l : List P} {out : P → D}

def Finished (x : Config P K D) : Prop := ∀ p, ∃ d, x.pc p = .done d

theorem finish [Fintype P] {n : ℕ} (h : x.Bound n) :
    ∃ l : List P, (x.run l).Finished := by
  suffices ∀ s : Finset P, ∃ l : List P, ∀ p ∈ s, ∃ d, (x.run l).pc p = .done d by
    obtain ⟨l,hl⟩ := this Finset.univ
    exact ⟨l,fun p => hl p (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨[],by simp⟩
  | @insert p s _ ih =>
    let r := List.replicate n p
    have hh : (x.run r).Bound n := by
      suffices ∀ l, (x.run l).Bound n from this r
      intro l
      induction l generalizing x with
      | nil => exact h
      | cons j l hh => exact hh (h.next _)
    obtain ⟨l,hl⟩ := ih hh
    refine ⟨r ++ l,?_⟩
    rw [run_append]
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · obtain ⟨d,hd⟩ := x.solo q (h q)
      exact ⟨d,retain hd _⟩
    · exact hl q hq'

theorem bound_run {n : ℕ} (h : x.Bound n) (l : List P) : (x.run l).Bound n := by
  induction l generalizing x with
  | nil => exact h
  | cons j l hh => exact hh (h.next _)

noncomputable def event (x : Config P K D) (l : List P) (t : ℕ) : Option (P × Call P K) :=
  if h : t < l.length then
    match (x.run (l.take t)).pc l[t] with
    | .done _ => none
    | .ask c _ => some (l[t],c)
  else none

theorem run_succ (x : Config P K D) (l : List P) {t : ℕ} (h : t < l.length) :
    x.run (l.take (t+1)) = (x.run (l.take t)).move l[t] := by
  rw [List.take_add_one,List.getElem?_eq_getElem h,run_append]
  rfl

noncomputable def tape (x : Config P K D) (l : List P) : Tape P K where
  len := l.length
  evt := x.event l
  mem t := (x.run (l.take t)).mem
  step t h := by
    rw [run_succ x l h,event,dite_eq_left h]
    cases e : (x.run (l.take t)).pc l[t] with
    | done => rw [frozen e]
    | ask => rw [moved e]

theorem did (he : ∀ p, (x.run l).pc p = .done (out p)) (p : P) :
    (x.tape l).Did p (x.pc p) 0 l.length (out p) := by
  let L := x.tape l
  suffices ∀ k t, t+k = l.length →
      L.Did p ((x.run (l.take t)).pc p) t l.length (out p) from
    by simpa [L] using this l.length 0 (by simp)
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [Nat.add_zero] at ht
    subst t
    rw [List.take_length,he]
    exact .done _ le_rfl (by intro _ _ _; omega)
  | succ k ih =>
    intro t h
    have lt : t < l.length := by omega
    have r := ih (t+1) (by omega)
    rw [run_succ _ _ lt] at r
    have ev : L.evt t = match (x.run (l.take t)).pc l[t] with
      | .done _ => none
      | .ask c _ => some (l[t],c) := by simp [L,tape,event,lt]
    by_cases e : p = l[t]
    · cases hv : (x.run (l.take t)).pc l[t] with
      | done =>
        rw [frozen hv] at r
        apply r.descend
        intro j hj hk c hc
        obtain rfl : j = t := by omega
        rw [hv] at ev; have e' := hc.2; rw [ev] at e'; contradiction
      | ask c f =>
        rw [moved hv,← e] at r
        simp only [update_self] at r
        rw [hv,← e] at ev
        rw [← e] at hv
        rw [hv]
        exact .ask le_rfl ⟨lt,ev⟩ (by intro j hj hk; omega) r
    · rw [other e] at r
      apply r.descend
      intro j hj hk c hc
      obtain rfl : j = t := by omega
      have h' := hc.2
      rw [ev] at h'
      split at h' <;> simp_all

end Config

end TruthMines.TwoShot
