module

public import TruthMines.SubConsensus.System
public import TruthMines.SubConsensus.Pulse

/-!
# Executing decision trees as ordinary state machines
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

namespace Lift

variable {P D : Type} {K : Kit}

abbrev W (P : Type) (K : Kit) (D : Type) := World P K (Tree P K D)

def next (_p : P) : Tree P K D → Instruction P K (Tree P K D) D
  | .done d => .done d
  | .ask c f => .ask c f

def system (m : Memory P K) (code : P → D → Tree P K D) : System P K (Tree P K D) D :=
  ⟨m,code,next⟩

def config (x : W P K D) : Config P K D := ⟨x.mem,x.pc⟩

variable {m : Memory P K} {code : P → D → Tree P K D} {u : P → D} {l : List P}
  {p : P} {d : D} {x : W P K D}

theorem decided : (system m code).Decided x p d ↔ x.pc p = .done d := by
  cases h : x.pc p <;> simp [System.Decided,system,h,next]

theorem move (x : W P K D) (p : P) :
    config ((system m code).step x p) = (config x).move p := by
  cases h : x.pc p <;> simp [config,System.step,system,next,h,Config.move]

theorem run :
    config ((system m code).run u l) = (Config.mk m fun p => code p (u p)).run l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    rw [System.run,List.foldl_append,Config.run_append]
    exact (move _ p).trans (congrArg (fun z => Config.move z p) ih)

theorem waitFree {n : ℕ} (h : ∀ p d, (code p d).Short n) :
    (system m code).WaitFree := by
  intro u s x hi he p often
  by_contra! fail
  have stop (t : ℕ) (d : D) : (x t).pc p ≠ .done d :=
    fun hd => fail t d (decided.mpr hd)
  have carry (k t b : ℕ) (ht : t ≤ b) (hs : ((x t).pc p).Short k) :
      ((x b).pc p).Short k := by
    induction b,ht using Nat.le_induction with
    | base => exact hs
    | succ b _ ih =>
      rw [he]
      by_cases e : p = s b
      · rw [← e]
        change ((config _).pc p).Short _
        rw [move]
        cases hx : (config (x b)).pc p with
        | done d => exact (stop b d hx).elim
        | ask c f =>
          change ((config (x b)).pc p).Short k at ih
          rw [hx] at ih
          obtain ⟨j,hj,hf⟩ := ih
          rw [Config.moved hx]
          simp only [update_self]
          exact (hf _).mono hj.le
      · rw [System.other _ _ e]; exact ih
  have dec (k : ℕ) : ∀ t, ((x t).pc p).Short k → False := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t ht
      obtain ⟨b,hb,hs⟩ := often t
      have hh := carry k t b hb ht
      change ((config (x b)).pc p).Short k at hh
      cases hx : (config (x b)).pc p with
      | done d => exact stop b d hx
      | ask c f =>
        rw [hx] at hh
        obtain ⟨j,hj,hf⟩ := hh
        apply ih _ hj (b+1)
        rw [he,hs]
        change ((config _).pc p).Short _
        rw [move,Config.moved hx]
        simp only [update_self]
        exact hf _
  exact dec n 0 (by rw [hi]; exact h p (u p))

theorem ordinary (h : ∀ p d, Tree.Ordinary (code p d)) : (system m code).Ordinary := by
  intro u l p q v f
  have hy : ∀ i, Tree.Ordinary ((config ((system m code).run u l)).pc i) := by
    rw [run]
    let c : Config P K D := ⟨m,fun i => code i (u i)⟩
    suffices ∀ y : Config P K D, (∀ i, Tree.Ordinary (y.pc i)) →
        ∀ i, Tree.Ordinary ((y.run l).pc i) from
      this c (fun i => h i _)
    induction l with
    | nil => exact fun _ hh => hh
    | cons j l ih =>
      intro y hh
      apply ih (y.move j)
      intro i
      by_cases e : i = j
      · subst i
        have hn := hh j
        cases hx : y.pc j with
        | done => rw [Config.frozen hx]; exact hn
        | ask =>
          rw [hx] at hn
          rw [Config.moved hx]
          simp only [update_self]
          exact hn.2 _
      · rw [Config.other e]; exact hh i
  specialize hy p
  change Tree.Ordinary (((system m code).run u l).pc p) at hy
  change next p _ ≠ _
  cases hx : ((system m code).run u l).pc p with
  | done => simp [next]
  | ask c g =>
    rw [hx] at hy
    intro he
    have hc := (Instruction.ask.inj he).1
    subst c
    exact hy.1

end Lift

end TruthMines.SubConsensus
