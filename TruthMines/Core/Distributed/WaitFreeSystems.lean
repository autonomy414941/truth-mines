module

public import TruthMines.Core.Distributed.SharedMemory
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unrestricted wait-free transition systems and finite-actor tree compilation

This module provides unrestricted shared-memory state machines (`Instruction`, `System`,
`World`), infinite-schedule wait-freedom and ranking-measure termination (`WaitFree`,
`waitFree_of_measure`), single-location register reads (`Narrow`), and—for finite process
sets `[Fintype P]`—Kőnig active-depth bounds (`Depth`, `WaitFree.depth`), existential
quota-free binary consensus split configurations (`Consensus`, `Fuel`, `split_of_both`,
`critical`), and uniform-cutoff decision-tree compilation (`cut`, `short`, `compiled`,
`Matches`, `Solves.compile`).
-/

@[expose] public section

namespace TruthMines.Core.Distributed.WaitFreeSystems

open Function
open TruthMines.Core.Distributed.SharedMemory

variable {P D : Type} {K : Kit}

/-- Unrestricted state-machine transition: either halt with decision `d` or issue an atomic
shared-memory call `c` and transition on its reply. -/
inductive Instruction (P : Type) (K : Kit) (S D : Type)
  | done (d : D)
  | ask (c : Call P K) (f : c.Result → S)

/-- Unrestricted shared-memory transition system without uniform pathwise bound assumptions. -/
structure System (P : Type) (K : Kit) (S D : Type) where
  mem : Memory P K
  start : P → D → S
  next : P → S → Instruction P K S D

/-- Global configuration of an unrestricted shared-memory transition system. -/
structure World (P : Type) (K : Kit) (S : Type) where
  mem : Memory P K
  pc : P → S

namespace System

open scoped Classical

variable {S : Type} (M : System P K S D)

/-- Initial configuration of `M` on input assignment `u`. -/
def init (u : P → D) : World P K S := ⟨M.mem, fun p => M.start p (u p)⟩

/-- Advance process `p` by one transition in `x`, stuttering if `p` has already decided. -/
noncomputable def step (x : World P K S) (p : P) : World P K S :=
  match M.next p (x.pc p) with
  | .done _ => x
  | .ask c f =>
    let r := c.eval p x.mem
    ⟨r.1, update x.pc p (f r.2)⟩

/-- Configuration reached from input assignment `u` after finite schedule `l`. -/
noncomputable def run (u : P → D) (l : List P) : World P K S := l.foldl M.step (M.init u)

/-- Process `p`'s next transition in `x` halts immediately with decision `d`. -/
def Decided (x : World P K S) (p : P) (d : D) : Prop := M.next p (x.pc p) = .done d

/-- Process `p` has not yet decided any output value in `x`. -/
def Active (x : World P K S) (p : P) : Prop := ∀ d, ¬M.Decided x p d

/-- Every process scheduled infinitely often in an infinite execution eventually decides. -/
def WaitFree : Prop :=
  ∀ (u : P → D) (s : ℕ → P) (x : ℕ → World P K S),
    x 0 = M.init u → (∀ t, x (t + 1) = M.step (x t) (s t)) →
    ∀ p, (∀ n, ∃ t ≥ n, s t = p) → ∃ t d, M.Decided (x t) p d

/-- Every decision reached after a finite schedule equals some process's input value. -/
def Valid : Prop :=
  ∀ (u : P → D) (l : List P) (p : P) (d : D),
    M.Decided (M.run u l) p d → ∃ q, u q = d

/-- All decisions reached after a common finite schedule agree. -/
def Agrees : Prop :=
  ∀ (u : P → D) (l : List P) (p q : P) (d e : D),
    M.Decided (M.run u l) p d → M.Decided (M.run u l) q e → d = e

/-- At most two distinct decision values appear across all processes after any finite schedule
(`2`-set agreement safety). -/
def Two : Prop :=
  ∀ (u : P → D) (l : List P), ∃ a b, ∀ (p : P) (d : D),
    M.Decided (M.run u l) p d → d = a ∨ d = b

/-- Only register operations and object calls are issued along reachable executions. -/
def Ordinary : Prop :=
  ∀ (u : P → D) (l : List P) (p q : P) (m : K.Msg)
    (f : (Call.post (K := K) q m).Result → S),
    M.next p ((M.run u l).pc p) ≠ .ask (.post q m) f

/-- Every register read continuation depends on a single specified register key. -/
def Narrow : Prop :=
  ∀ p x g, M.next p x = .ask .read g →
    ∃ r : K.Key, ∀ a b : K.Key → K.Msg, a r = b r → g a = g b

/-- Wait-free consensus specification (`WaitFree`, `Valid`, and `Agrees`). -/
structure Solves : Prop where
  live : M.WaitFree
  valid : M.Valid
  agree : M.Agrees

variable {M} {x : World P K S} {p q : P} {d : D}

theorem stopped (h : M.Decided x p d) : M.step x p = x := by
  unfold Decided at h
  simp [step, h]

theorem other (M : System P K S D) (x : World P K S) (h : q ≠ p) :
    (M.step x p).pc q = x.pc q := by
  unfold step
  split
  · rfl
  · exact update_of_ne h _ _

theorem keep (h : M.Decided x p d) (q : P) : M.Decided (M.step x q) p d := by
  by_cases e : p = q
  · subst q; rwa [stopped h]
  · unfold Decided; rw [M.other x e]; exact h

/-- Wait-freedom holds whenever an active step of process `p` strictly decreases a local
natural-number ranking measure `cost (w.pc p)`. -/
theorem waitFree_of_measure (M : System P K S D) (cost : S → ℕ)
    (hdec : ∀ (w : World P K S) (p : P),
      M.Active w p → cost ((M.step w p).pc p) < cost (w.pc p)) :
    M.WaitFree := by
  intro u s x _ he p often
  by_contra! h
  let c : ℕ → ℕ := fun n => cost ((x n).pc p)
  have st (n : ℕ) (e : s n = p) : c (n + 1) < c n := by
    dsimp only [c]
    rw [he, e]
    exact hdec (x n) p (h n)
  have dec : Antitone c := by
    apply antitone_nat_of_succ_le
    intro n
    by_cases hn : s n = p
    · exact (st n hn).le
    · dsimp only [c]
      rw [he, M.other (x n) (Ne.symm hn)]
  have ex : ∃ b, ∃ j, c j = b := ⟨c 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec ex
  obtain ⟨i, hi, hs⟩ := often n
  have sm := (st i hs).trans_le (dec hi)
  rw [hn] at sm
  exact Nat.find_min ex sm ⟨i + 1, rfl⟩

/-- Active-step depth bound from configuration `x`; already-decided actors may stutter. -/
inductive Depth (M : System P K S D) : World P K S → ℕ → Prop
  | mk {x : World P K S} {n : ℕ} (r : P → ℕ)
      (dec : ∀ p, M.Active x p → r p < n)
      (h : ∀ p, M.Active x p → Depth M (M.step x p) (r p)) : Depth M x n

theorem Depth.next {n : ℕ} (h : M.Depth x n) (ha : M.Active x p) :
    ∃ k < n, M.Depth (M.step x p) k := by
  cases h with | mk r dec he => exact ⟨r p, dec p ha, he p ha⟩

section FiniteActors

variable [Fintype P]

private theorem unbounded (h : ¬∃ n, M.Depth x n) :
    ∃ p, M.Active x p ∧ ¬∃ n, M.Depth (M.step x p) n := by
  by_contra e
  have aux (p : P) : ∃ n, M.Active x p → M.Depth (M.step x p) n := by
    by_cases hp : M.Active x p
    · have h' : ∃ n, M.Depth (M.step x p) n := by_contra fun hn => e ⟨p, hp, hn⟩
      obtain ⟨n, hn⟩ := h'
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose r hr using aux
  apply h
  refine ⟨(∑ p, r p) + 1, .mk r (fun p _ => ?_) hr⟩
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _))

private theorem often (s : ℕ → P) : ∃ p, ∀ n, ∃ t ≥ n, s t = p := by
  by_contra! h
  choose r hr using h
  exact hr _ _ (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (s (∑ p, r p)))) rfl

/-- On a finite process set `[Fintype P]`, wait-freedom implies a finite active-step `Depth`
bound from `M.init u` for every fixed input assignment `u`. -/
theorem WaitFree.depth (h : M.WaitFree) (u : P → D) : ∃ n, M.Depth (M.init u) n := by
  by_contra bad
  let T := { x : World P K S // ¬∃ n, M.Depth x n }
  choose s hs using fun x : T => unbounded x.property
  let f (x : T) : T := ⟨M.step x.val (s x), (hs x).2⟩
  let r (n : ℕ) := f^[n] (⟨M.init u, bad⟩ : T)
  have he (n : ℕ) : (r (n + 1)).val = M.step (r n).val (s (r n)) := by
    unfold r
    rw [iterate_succ_apply']
  obtain ⟨p, hp⟩ := often (fun n => s (r n))
  obtain ⟨n, d, hd⟩ := h u _ (fun n => (r n).val) rfl he p hp
  obtain ⟨t, ht, eq⟩ := hp n
  have ended : M.Decided (r t).val p d := by
    clear eq
    induction t, ht using Nat.le_induction with
    | base => exact hd
    | succ k _ ih =>
      rw [he]
      exact keep ih _
  exact (hs (r t)).1 d (by rw [eq]; exact ended)

end FiniteActors

end System

section BinaryConsensus

open scoped Classical

/-- Binary consensus for bounded-depth decision-tree protocols without per-instance access
quotas. -/
structure Consensus (M : Protocol P K) : Prop where
  bounded : ∃ n, ∀ u, (M.start u).Bound n
  safe : ∀ u, (M.start u).Safe
  valid : ∀ u d, (M.start u).Possible d → ∃ p, u p = d

section Fuel

variable [Fintype P] {x : Config P K Bool} {n : ℕ}

/-- Aggregate remaining call-depth budget `n = ∑ p, r p` across a finite process set `[Fintype P]`
such that each process `p`'s local tree satisfies `(x.pc p).Short (r p)`. -/
def Fuel (x : Config P K Bool) (n : ℕ) : Prop :=
  ∃ r : P → ℕ, (∑ p, r p) = n ∧ ∀ p, (x.pc p).Short (r p)

theorem fuel (h : x.Bound n) : ∃ m, Fuel x m := ⟨_, fun _ => n, rfl, h⟩

theorem Fuel.bound (h : Fuel x n) : x.Bound n := by
  obtain ⟨r, rfl, hr⟩ := h
  exact fun p => (hr p).mono (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ p))

theorem Fuel.step {p : P} {c : Call P K} {f : c.Result → Tree P K Bool}
    (h : Fuel x n) (hp : x.pc p = .ask c f) : ∃ m < n, Fuel (x.move p) m := by
  obtain ⟨r, rfl, hr⟩ := h
  have hh := hr p
  rw [hp] at hh
  obtain ⟨v, hv, ht⟩ := hh
  let t := update r p v
  refine ⟨∑ j, t j, ?_, t, rfl, ?_⟩
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases e : i = p
      · subst i; simpa [t] using hv.le
      · exact le_of_eq (update_of_ne e _ _)
    · exact ⟨p, Finset.mem_univ p, by simpa [t] using hv⟩
  · intro j
    by_cases e : j = p
    · subst j
      rw [Config.moved hp]
      simp only [t, update_self]
      exact ht _
    · rw [Config.other e, show t j = r j from update_of_ne e _ _]
      exact hr j

/-- From any bivalent, safe configuration carrying `Fuel x n` on a finite process set
`[Fintype P]`, there exists a configuration `y`, a fuel bound `m`, and a surjective partition
`team` satisfying `Fuel y m ∧ y.Split team` (an existential configuration guarantee; the
conclusion does not carry an explicit schedule witness relating `y` to `x`). -/
theorem split_of_both (h : x.Both) (hs : x.Safe) (hf : Fuel x n) :
    ∃ (y : Config P K Bool) (m : ℕ) (team : P → Bool), Fuel y m ∧ y.Split team := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases last : ∀ i, ¬(x.move i).Both
    · obtain ⟨t, ht⟩ := h.split hs hf.bound last
      exact ⟨x, n, t, hf, ht⟩
    push Not at last
    obtain ⟨p, hp⟩ := last
    obtain ⟨c, f, e⟩ := h.awake hs p
    obtain ⟨m, hm, hf'⟩ := hf.step e
    exact ih m hm hp (hs.next _) hf'

/-- Given a quota-free bounded-depth binary `Consensus` protocol on a finite process set
`[Fintype P]` with `[Nontrivial P]` (`|P| ≥ 2`), there exists a configuration `y`, a fuel bound
`m`, and a surjective partition `team` satisfying `Fuel y m ∧ y.Split team` (an existential
configuration guarantee; the conclusion does not carry an explicit input or schedule witness
relating `y` to `M`). -/
theorem critical [Nontrivial P] {M : Protocol P K} (h : Consensus M) :
    ∃ (y : Config P K Bool) (m : ℕ) (team : P → Bool), Fuel y m ∧ y.Split team := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let u := fun i : P => decide (i = q)
  have onto : Surjective u := by
    rintro (_ | _)
    · exact ⟨p, by simp [u, hpq]⟩
    · exact ⟨q, by simp [u]⟩
  obtain ⟨n, hb⟩ := h.bounded
  obtain ⟨m, hm⟩ := fuel (hb u)
  refine split_of_both ?_ (h.safe u) hm
  intro d
  obtain ⟨i, hi⟩ := onto d
  have he : (M.start u).pc i = (M.start fun _ => d).pc i := by
    simp [Protocol.start, hi]
  obtain ⟨e, hl, hr⟩ :=
    Config.common (x := M.start u) (y := M.start fun _ => d) rfl he (hb u i)
  obtain ⟨_, hd⟩ := h.valid _ _ hr
  rwa [hd]

end Fuel

namespace System

variable {S : Type} {M : System P K S Bool} {x : World P K S} {y : Config P K Bool}
  {p : P} {d : Bool}

/-- Finite-depth truncation of an unrestricted binary transition system into a decision tree. -/
def cut (M : System P K S Bool) (p : P) (s : S) : ℕ → Tree P K Bool
  | 0 => match M.next p s with
    | .done d => .done d
    | .ask .. => .done false
  | n + 1 => match M.next p s with
    | .done d => .done d
    | .ask c f => .ask c fun r => M.cut p (f r) n

theorem short (M : System P K S Bool) (p : P) (s : S) (n : ℕ) :
    (M.cut p s n).Short n := by
  induction n generalizing s with
  | zero => rw [cut]; split <;> exact trivial
  | succ n ih =>
    rw [cut]
    split
    · exact trivial
    · exact ⟨n, by omega, fun _ => ih _⟩

/-- Decision-tree protocol obtained by truncating every process's initial state in `M` at depth
`n`. -/
def compiled (M : System P K S Bool) (n : ℕ) : Protocol P K :=
  ⟨M.mem, fun i d => M.cut i (M.start i d) n⟩

/-- Simulation invariant coupling an unrestricted configuration `x` of `M` with a truncated
decision-tree configuration `y` whose remaining cutoffs dominate an active `Depth` bound of `x`. -/
structure Matches (M : System P K S Bool) (x : World P K S) (y : Config P K Bool) : Prop where
  mem : x.mem = y.mem
  code : ∃ n, M.Depth x n ∧ ∀ p, ∃ k ≥ n, y.pc p = M.cut p (x.pc p) k

theorem Matches.view (h : Matches M x y) (e : y.pc p = .done d) : M.Decided x p d := by
  obtain ⟨n, hn, hs⟩ := h.code
  obtain ⟨k, _, hp⟩ := hs p
  cases hw : M.next p (x.pc p) with
  | done b =>
    have hd : y.pc p = .done b := by rw [hp]; cases k <;> simp [cut, hw]
    unfold Decided; rw [hw, Tree.done.inj (hd.symm.trans e)]
  | ask c f =>
    obtain ⟨j, hj, _⟩ := hn.next (p := p) (by intro a; simp [Decided, hw])
    cases k with
    | zero => omega
    | succ k => simp [hp, cut, hw] at e

theorem Matches.step (h : Matches M x y) (p : P) : Matches M (M.step x p) (y.move p) := by
  have hm := h.mem
  obtain ⟨n, hn, hs⟩ := h.code
  obtain ⟨k, _, hp⟩ := hs p
  cases hw : M.next p (x.pc p) with
  | done b =>
    have hd : y.pc p = .done b := by rw [hp]; cases k <;> simp [cut, hw]
    rwa [stopped (show M.Decided x p b from hw), Config.frozen hd]
  | ask c f =>
    obtain ⟨j, hj, hj'⟩ := hn.next (p := p) (by intro a; simp [Decided, hw])
    cases k with
    | zero => omega
    | succ k =>
      have hd : y.pc p = .ask c (fun r => M.cut p (f r) k) := by simp [hp, cut, hw]
      refine ⟨?_, j, hj', ?_⟩
      · rw [Config.moved hd]; simp only [System.step, hw, hm]
      intro q
      by_cases e : q = p
      · subst q
        refine ⟨k, by omega, ?_⟩
        rw [Config.moved hd]
        simp only [System.step, hw, hm, update_self]
      · rw [M.other _ e, Config.other e]
        obtain ⟨v, hv, he⟩ := hs q
        exact ⟨v, hj.le.trans hv, he⟩

/-- On a finite process set `[Fintype P]`, any wait-free unrestricted binary consensus system `M`
(`M.Solves`) compiles at a uniform depth cutoff `n` to a bounded-depth decision-tree `Consensus`
protocol `M.compiled n`. -/
theorem Solves.compile [Fintype P] (h : M.Solves) : ∃ n, Consensus (M.compiled n) := by
  choose r hr using h.live.depth
  let n := ∑ u, r u
  have cap (u : P → Bool) : r u ≤ n :=
    Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have link (u : P → Bool) (l : List P) :
      Matches M (M.run u l) (((M.compiled n).start u).run l) := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨rfl, r u, hr u, fun _ => ⟨n, cap u, rfl⟩⟩
    | append_singleton l p ih =>
      rw [run, List.foldl_append, Config.run_append]
      exact ih.step p
  refine ⟨n, ⟨n, fun u p => M.short p (M.start p (u p)) n⟩, ?_, ?_⟩
  · intro u l p q d e hd he
    exact h.agree u l p q d e ((link u l).view hd) ((link u l).view he)
  · rintro u d ⟨l, p, hd⟩
    exact h.valid u l p d ((link u l).view hd)

end System

end BinaryConsensus

end TruthMines.Core.Distributed.WaitFreeSystems
