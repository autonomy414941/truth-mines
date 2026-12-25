module

public import TruthMines.Results.TwoRegisters.Attempt

/-!
# Once both entries are at least r

We will prove stability only under the assumption of three distinct
decisions. A stable round cannot be retried after both entries reach
its number. Every later post by a worker still in that round is
therefore part of its last attempt.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

def Stage.index : Stage → ℕ
  | .putL => 0
  | .readR => 1
  | .putR => 2
  | .readL => 3
  | .stopped => 4

namespace Exec

variable {D : Type} [Inhabited D] {E : Exec D} {t u v r : ℕ} {i k : Name} {j : Slot}

def High (E : Exec D) (r t : ℕ) := ∀ j, r ≤ (E.mem t j).tag

def Stable (E : Exec D) (r : ℕ) := ∀ ⦃t u⦄, E.High r t → t ≤ u → E.High r u

theorem Stable.first (E : Exec D) : E.Stable 1 := by
  intro t u ht h
  induction u, h using Nat.le_induction with
  | base => exact ht
  | succ u _ ih =>
    intro j
    rcases E.mem_step j u with ⟨e,_⟩|⟨k,_,e⟩ <;> rw [e]
    · exact ih j
    exact E.pos k u

theorem Stable.post (h : E.Stable r) (ht : E.High r t) (le : t ≤ u)
    (hp : E.Post j i u) : r ≤ E.rd i u := by
  have g := h ht (show t ≤ u+1 by omega) j
  rw [hp.after] at g
  exact g

theorem Normal.high (h : E.Normal i t) : E.High (E.rd i t) t :=
  fun j => (h.2.2 j).symm.le

theorem Round.high (F : E.Round r) (i : Name) : E.High r (F.time i) :=
  fun j => (((F.normal i).2.2 j).trans (F.number i)).ge

theorem Round.no_late (F : E.Round r) (h : E.Read i t) (e : E.rd i t = r) :
    ∀ j, (E.mem t j).tag ≤ r := by
  rcases (F.before e.le).eq_or_lt with he|hl
  · subst t
    exact fun j => ((F.normal i).2.2 j).le.trans e.le
  have live : E.op i (t+1) ≠ .stopped :=
    F.live ((E.mono i hl).trans (F.number i).le)
  exact fun j => (h.bound live j).trans e.le

theorem Round.strict (F : E.Round r) (ht : E.High r t) (hs : E.schedule t = some i)
    (e : E.rd i t = r) (en : E.rd i (t+1) = r) :
    (E.op i t).index < (E.op i (t+1)).index := by
  have v := visit hs
  have ne := F.live e.le
  unfold High at ht
  unfold op rd at *
  generalize E.loc i (t+1) = y at v en ⊢
  cases v with
  | left h | right h | save h _ => simp [h,Local.atStage,Stage.index]
  | retry _ le miss =>
    exact (miss ⟨le_antisymm (le _) ((e ▸ ht .left) : _),
      le_antisymm (le _) ((e ▸ ht .right) : _)⟩).elim
  | done h => exact (ne h).elim
  | normal _ _ | late _ _ _ =>
    change (E.loc i t).round + 1 = r at en
    omega

theorem Round.later (F : E.Round r) (h : E.Stable r)
    (ht : E.High r t) (hs : E.schedule t = some i)
    (et : E.rd i t = r) (eu : E.rd i u = r) (lt : t < u) :
    (E.op i t).index < (E.op i u).index := by
  have mid (v : ℕ) (h1 : t ≤ v) (h2 : v ≤ u) : E.rd i v = r :=
    le_antisymm ((E.mono i h2).trans eu.le) (et.ge.trans (E.mono i h1))
  have mono : ∀ s, t+1 ≤ s → s ≤ u → (E.op i t).index < (E.op i s).index := by
    intro s le
    induction s, le using Nat.le_induction with
    | base => exact fun g => F.strict ht hs et (mid _ (by omega) g)
    | succ s g ih =>
      intro e
      have sub := ih (by omega)
      by_cases a : E.schedule s = some i
      · exact sub.trans (F.strict (h ht (by omega)) a (mid _ (by omega) (by omega))
          (mid _ (by omega) e))
      unfold op
      rw [still a]
      exact sub
  exact mono _ lt le_rfl

theorem Round.Attempt.finalL {F : E.Round r} (A : F.Attempt i) (h : E.Stable r)
    (high : E.High r t) (p : E.Post .left i t) (e : E.rd i t = r) : t = A.l := by
  rcases (A.lastL p e).eq_or_lt with eq|lt
  · exact eq
  have g := F.later h high p.1 e A.numL lt
  rw [p.2,A.left.2] at g
  exact (lt_irrefl _ g).elim

theorem Round.Attempt.finalB {F : E.Round r} (A : F.Attempt i) (h : E.Stable r)
    (high : E.High r t) (p : E.Post .right i t) (e : E.rd i t = r) : t = A.b := by
  rcases (A.lastB p e).eq_or_lt with eq|lt
  · exact eq
  have g := F.later h high p.1 e A.numB lt
  rw [p.2,A.right.2] at g
  exact (lt_irrefl _ g).elim

theorem owner_after (p : E.Post j i t) (lt : t < u) (tag : (E.mem u j).tag = r)
    (none : ∀ k v, t < v → v < u → E.Post j k v → E.rd k v = r → False) :
    (E.mem u j).owner = i := by
  by_cases e : ∃ v, t < v ∧ v < u ∧ ∃ k, E.Post j k v
  · obtain ⟨v,hv,⟨ht,k,hk⟩,hl⟩ :=
      last_before (p := fun v => t < v ∧ ∃ k, E.Post j k v)
        (let ⟨v,a,b,c⟩ := e; ⟨v,b,a,c⟩)
    have he := (mem_same (E := E) (j := j) hv
      fun x a b g => hl x a b ⟨by omega,g⟩).trans hk.after
    rw [he] at tag
    exact (none k v ht hv hk tag).elim
  rw [mem_same (E := E) (j := j) lt (fun v a b g => e ⟨v,a,b,g⟩),p.after]
  rfl

end Exec

end TruthMines.Results.TwoRegisters
