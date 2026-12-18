module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Shared-memory objects, decision trees, critical splits, and execution tapes

This module provides reusable well-founded decision-tree shared-memory primitives across
consensus and Herlihy-hierarchy formalizations:

* **Deterministic shared objects, kits, and registers/logs**: `Object`, `Kit`, `Memory`,
  `Call` (`Result`, `eval`, `cost`, `Here`, `query`, `target`, `genuine`, `Wipes`, `Comm`,
  `classify`), and `OrdinaryCall`.
* **Well-founded local decision trees**: `Tree` (`bind`, `Short`, `Limit`, `Ordinary`, `Uses`,
  monotonicity, tail projections, and monadic `bind` composition; branching over `c.Result` may
  be infinite while `Short` bounds call depth along every branch).
* **Decision-tree configurations, bivalence, and critical splits**: `Config` (`move`, `run`,
  `Possible`, `Safe`, `Bound`, `solo`, `Both`, `Split`, `Split.same`, `Split.location`,
  `common`, `Finished`, `finish`, `bound_run`, `tape`, `did`) and `Protocol`.
* **Execution tapes and interval ownership**: `Tape` (`At`, `Quiet`, `answer`, `Did`,
  `Own`, `Part`, `Part.split`, `At.unique`).
-/

@[expose] public section

namespace TruthMines.Core.Distributed.SharedMemory

open Function

/-- An operation includes its arguments. The state and response are deterministic. -/
structure Object where
  State : Type
  Op : Type
  Reply : Type
  run : Op → State → State × Reply

/-- A family of object instances, register names, and message alphabet. -/
structure Kit where
  Id : Type
  obj : Id → Object
  Key : Type
  Msg : Type

variable {P : Type} {K : Kit}

/-- Shared memory combining typed object instances, atomic registers, and helper logs. -/
structure Memory (P : Type) (K : Kit) where
  cells : ∀ i, (K.obj i).State
  regs : K.Key → K.Msg
  logs : P → List (P × K.Msg)

/-- A single atomic shared-memory access: full-array register snapshot, blind register write,
proper-subset helper post, or invocation of a typed object instance. -/
inductive Call (P : Type) (K : Kit)
  | read
  | write (k : K.Key) (v : K.Msg)
  | post (except : P) (v : K.Msg)
  | use (i : K.Id) (op : (K.obj i).Op)

/-- Reply type returned by an atomic `Call`. -/
def Call.Result : Call P K → Type
  | .read => K.Key → K.Msg
  | .write .. => Unit
  | .post .. => List (P × K.Msg)
  | .use i _ => (K.obj i).Reply

/-- Operational transition and reply of an atomic `Call` by process `p`. -/
noncomputable def Call.eval (p : P) (m : Memory P K) :
    (c : Call P K) → Memory P K × c.Result := by
  classical
  exact fun
    | .read => (m, m.regs)
    | .write k v => ({ m with regs := update m.regs k v }, ())
    | .post e v => if p = e then (m, []) else
        ({ m with logs := update m.logs e (m.logs e ++ [(p, v)]) }, m.logs e)
    | .use i a =>
        let y := (K.obj i).run a (m.cells i)
        ({ m with cells := update m.cells i y.1 }, y.2)

/-- Unit access cost indicator for object instance `i`. -/
noncomputable def Call.cost (i : K.Id) : Call P K → ℕ := by
  classical
  exact fun
    | .use j _ => if j = i then 1 else 0
    | _ => 0

/-- No use of proper-subset log helpers. -/
def OrdinaryCall : Call P K → Prop
  | .post .. => False
  | _ => True

namespace Call

open scoped Classical

variable {i : K.Id} {p q : P} {c d : Call P K} {m : Memory P K}

/-- Whether `c` invokes the distinguished object instance `i`. -/
def Here (i : K.Id) (c : Call P K) : Prop := ∃ a, c = .use i a

/-- Extract the operation submitted to object instance `i`, if any. -/
noncomputable def query (i : K.Id) (c : Call P K) : Option (K.obj i).Op :=
  if h : c.Here i then some h.choose else none

@[simp] theorem use_here (a : (K.obj i).Op) : (use (P := P) i a).Here i :=
  ⟨a, rfl⟩

@[simp] theorem use_query (a : (K.obj i).Op) :
    (use (P := P) i a).query i = some a := by
  let h := use_here (P := P) a
  rw [query, dite_eq_left h]
  have e := h.choose_spec
  exact congrArg some (eq_of_heq ((Call.use.inj e).2.symm))

theorem cost_here (a : (K.obj i).Op) : (use (P := P) i a).cost i = 1 := by
  simp [cost]

/-- Shared helper or object address targeted by a non-register operation. -/
def target : Call P K → Option (P ⊕ K.Id)
  | .read | .write .. => none
  | .use i _ => some (.inr i)
  | .post i _ => some (.inl i)

/-- Whether process `p`'s call is not an excluded no-op helper post. -/
def genuine (p : P) : Call P K → Prop
  | .post i _ => p ≠ i
  | _ => True

/-- Executing `c` by `p` is completely hidden when `d` by `q` immediately follows. -/
def Wipes (m : Memory P K) (p : P) (c : Call P K) (q : P) (d : Call P K) : Prop :=
  d.eval q (c.eval p m).1 = d.eval q m

/-- Executing `c` by `p` and `d` by `q` commute in state and leave `d`'s reply unchanged. -/
def Comm (m : Memory P K) (p : P) (c : Call P K) (q : P) (d : Call P K) : Prop :=
  (d.eval q (c.eval p m).1).1 = (c.eval p (d.eval q m).1).1 ∧
  (d.eval q (c.eval p m).1).2 = (d.eval q m).2

/-- Two atomic calls either overwrite, commute, or genuinely contend on the same non-register
helper/object address. -/
theorem classify (m : Memory P K) (p : P) (c : Call P K) (q : P) (d : Call P K) :
    Wipes m p c q d ∨ Wipes m q d p c ∨ Comm m p c q d ∨
    (c.genuine p ∧ d.genuine q ∧ c.target = d.target ∧ c.target ≠ none) := by
  by_cases hp : c.genuine p
  case neg =>
    left
    cases c <;> simp [genuine] at hp
    simp [Wipes, eval, hp]
  by_cases hq : d.genuine q
  case neg =>
    right; left
    cases d <;> simp [genuine] at hq
    simp [Wipes, eval, hq]
  by_cases hu : c.target = d.target ∧ c.target ≠ none
  · exact .inr (.inr (.inr ⟨hp, hq, hu⟩))
  cases c <;> cases d <;> simp [target, genuine] at hp hq hu
  all_goals try first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  all_goals try
    solve
    | right; right; left; simp [Comm, eval, hp, hq]; rfl
    | right; right; left
      simp [Comm, eval, hp, hq, update_of_ne, hu, Ne.symm hu, update_comm hu]; rfl
  all_goals
    rename_i k a k' b
    by_cases h : k = k'
    · subst k'; left; simp [Wipes, eval]
    · right; right; left; simp [Comm, eval, update_comm h]; rfl

end Call

/-- A well-founded local decision tree over atomic shared-memory calls (with potentially infinite
branching when `c.Result` is infinite). -/
inductive Tree (P : Type) (K : Kit) (D : Type)
  | done (d : D)
  | ask (c : Call P K) (f : c.Result → Tree P K D)

variable {D E : Type}

/-- Sequential composition of local decision trees. -/
def Tree.bind (g : D → Tree P K E) : Tree P K D → Tree P K E
  | .done d => g d
  | .ask c f => .ask c fun r => (f r).bind g

@[simp] theorem Tree.bind_done (d : D) (g : D → Tree P K E) :
    (Tree.done d).bind g = g d := rfl

@[simp] theorem Tree.bind_ask (c : Call P K) (f : c.Result → Tree P K D)
    (g : D → Tree P K E) :
    (Tree.ask c f).bind g = .ask c fun r => (f r).bind g := rfl

/-- Uniform upper bound on the number of atomic calls along every branch. -/
def Tree.Short : Tree P K D → ℕ → Prop
  | .done _, _ => True
  | .ask c f, n => ∃ k < n, ∀ r : c.Result, (f r).Short k

/-- Per-instance access quota along every branch, including unreachable branches. -/
def Tree.Limit (i : K.Id) : Tree P K D → ℕ → Prop
  | .done _, _ => True
  | .ask c f, n => ∃ k, k + c.cost i ≤ n ∧ ∀ r : c.Result, (f r).Limit i k

/-- Decision tree using no proper-subset log helpers on any branch. -/
def Tree.Ordinary : Tree P K D → Prop
  | .done _ => True
  | .ask c f => OrdinaryCall c ∧ ∀ r, (f r).Ordinary

namespace Tree

open scoped Classical

variable {n m k : ℕ} {a : K.Id} {t x : Tree P K D} {α : Type}
  {tag : Call P K → Option α} {R S : α → Prop}

theorem Short.mono (h : t.Short k) (hle : k ≤ n) : t.Short n := by
  cases t with
  | done => exact trivial
  | ask c f =>
    obtain ⟨i, hi, hf⟩ := h
    exact ⟨i, hi.trans_le hle, hf⟩

theorem Limit.mono (h : t.Limit a k) (hle : k ≤ n) : t.Limit a n := by
  cases t with
  | done => exact trivial
  | ask c f =>
    obtain ⟨i, hi, hf⟩ := h
    exact ⟨i, hi.trans hle, hf⟩

theorem Short.tail {c : Call P K} {f : c.Result → Tree P K D}
    (h : (Tree.ask c f).Short (n + 1)) (r : c.Result) : (f r).Short n := by
  obtain ⟨l, hl, hf⟩ := h
  exact (hf r).mono (by omega)

theorem Limit.tail {c : Call P K} {f : c.Result → Tree P K D}
    (h : (Tree.ask c f).Limit a n) (r : c.Result) : (f r).Limit a n := by
  obtain ⟨l, hl, hf⟩ := h
  exact (hf r).mono (by omega)

/-- Every tagged call in the tree satisfies predicate `R`. -/
def Uses (tag : Call P K → Option α) (R : α → Prop) : Tree P K D → Prop
  | .done _ => True
  | .ask c f => (∀ a, tag c = some a → R a) ∧ ∀ r, (f r).Uses tag R

theorem Uses.weaken (h : x.Uses tag R) (sub : ∀ a, R a → S a) : x.Uses tag S := by
  induction x with
  | done => exact trivial
  | ask c f ih => exact ⟨fun a e => sub _ (h.1 _ e), fun r => ih r (h.2 _)⟩

theorem Short.bind {g : D → Tree P K E} (h : x.Short n) (hg : ∀ d, (g d).Short m) :
    (x.bind g).Short (n + m) := by
  induction x generalizing n with
  | done d => exact (hg d).mono (by omega)
  | ask c f ih =>
    obtain ⟨a, ha, hf⟩ := h
    exact ⟨a + m, by omega, fun r => ih r (hf r)⟩

theorem Limit.bind {g : D → Tree P K E} {i : K.Id} (h : x.Limit i n)
    (hg : ∀ d, (g d).Limit i m) : (x.bind g).Limit i (n + m) := by
  induction x generalizing n with
  | done d => exact (hg d).mono (by omega)
  | ask c f ih =>
    obtain ⟨a, ha, hf⟩ := h
    exact ⟨a + m, by omega, fun r => ih r (hf r)⟩

theorem Uses.bind {g : D → Tree P K E} (h : x.Uses tag R)
    (hg : ∀ d, (g d).Uses tag R) : (x.bind g).Uses tag R := by
  induction x with
  | done d => exact hg d
  | ask c f ih => exact ⟨h.1, fun r => ih r (h.2 _)⟩

theorem Ordinary.bind {g : D → Tree P K E} (h : x.Ordinary)
    (hg : ∀ d, (g d).Ordinary) : (x.bind g).Ordinary := by
  induction x with
  | done d => exact hg d
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

end Tree

/-- Global configuration of a decision-tree protocol: shared memory and one local decision tree
per process. -/
structure Config (P : Type) (K : Kit) (D : Type) where
  mem : Memory P K
  pc : P → Tree P K D

namespace Config

/-- Advance process `p` by one atomic call if `x.pc p` is `.ask`, leaving `x` unchanged when
`x.pc p` is `.done`. -/
noncomputable def move (x : Config P K D) (p : P) : Config P K D := by
  classical
  exact match x.pc p with
    | .done _ => x
    | .ask c f =>
      let y := c.eval p x.mem
      ⟨y.1, update x.pc p (f y.2)⟩

/-- Execute a finite list of process steps from configuration `x` via left fold of `move`. -/
noncomputable def run (x : Config P K D) (ps : List P) : Config P K D :=
  ps.foldl move x

variable {x y : Config P K D} {p q : P} {d e : D} {n : ℕ}

@[simp] theorem run_nil (x : Config P K D) : x.run [] = x := rfl

@[simp] theorem run_cons (x : Config P K D) (i : P) (l : List P) :
    x.run (i :: l) = (x.move i).run l := rfl

theorem run_append (x : Config P K D) (s t : List P) :
    x.run (s ++ t) = (x.run s).run t := List.foldl_append

theorem frozen (h : x.pc p = .done d) : x.move p = x := by simp [move, h]

open scoped Classical in
theorem moved {c : Call P K} {f : c.Result → Tree P K D} (h : x.pc p = .ask c f) :
    x.move p = ⟨(c.eval p x.mem).1, update x.pc p (f (c.eval p x.mem).2)⟩ := by
  simp [move, h]

open scoped Classical

theorem other (h : q ≠ p) : (x.move p).pc q = x.pc q := by
  cases e : x.pc p with
  | done => rw [frozen e]
  | ask => rw [moved e]; exact update_of_ne h _ _

theorem keep (h : x.pc p = .done d) (q : P) : (x.move q).pc p = .done d := by
  by_cases e : p = q
  · subst q; rwa [frozen h]
  · rwa [other e]

theorem retain (h : x.pc p = .done d) (l : List P) : (x.run l).pc p = .done d := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih => exact ih (keep h i)

/-- Decision value `d` is reachable by some process after a finite schedule from `x`. -/
def Possible (x : Config P K D) (d : D) : Prop :=
  ∃ (l : List P) (p : P), (x.run l).pc p = .done d

/-- All processes that reach `.done` after any common finite schedule from `x` agree. -/
def Safe (x : Config P K D) : Prop :=
  ∀ (l : List P) (i j : P) (d e : D),
    (x.run l).pc i = .done d → (x.run l).pc j = .done e → d = e

/-- Uniform call-depth bound `n` on every process's current local decision tree in `x`. -/
def Bound (x : Config P K D) (n : ℕ) : Prop := ∀ p, (x.pc p).Short n

theorem Safe.next (h : x.Safe) (i : P) : (x.move i).Safe :=
  fun l => h (i :: l)

theorem Bound.next (h : x.Bound n) (i : P) : (x.move i).Bound n := by
  intro j
  by_cases eq : j = i
  · subst j
    cases hx : x.pc i with
    | done => rw [frozen hx]; exact h _
    | ask =>
      have u := h i
      rw [hx] at u
      obtain ⟨l, hl, hf⟩ := u
      rw [moved hx]
      simp only [update_self]
      exact (hf _).mono hl.le
  · rw [other eq]
    exact h _

theorem solo (x : Config P K D) (p : P) (h : (x.pc p).Short n) :
    ∃ d, (x.run (List.replicate n p)).pc p = .done d := by
  induction n generalizing x with
  | zero =>
    cases e : x.pc p with
    | done d => exact ⟨d, e⟩
    | ask => simp [e, Tree.Short] at h
  | succ n ih =>
    rw [List.replicate_succ, run_cons]
    cases e : x.pc p with
    | done d => exact ⟨d, retain (keep e _) _⟩
    | ask =>
      apply ih
      rw [e] at h
      rw [moved e]
      simp only [update_self]
      exact h.tail _

theorem Possible.of_next (h : (x.move p).Possible d) : x.Possible d := by
  obtain ⟨l, i, hi⟩ := h
  exact ⟨p :: l, i, hi⟩

theorem Safe.unique (h : x.Safe) (hp : x.pc p = .done d) (he : x.Possible e) :
    d = e := by
  obtain ⟨l, i, hi⟩ := he
  exact h l p i d e (retain hp _) hi

variable {b : Config P K Bool} {team : P → Bool} {c d' : Call P K}

/-- Both binary outcomes `false` and `true` are `Possible` from configuration `x`. -/
def Both (x : Config P K Bool) : Prop := ∀ d, x.Possible d

/-- Which side of the partition takes the first step fixes the binary output. -/
structure Split (x : Config P K Bool) (team : P → Bool) : Prop where
  onto : Surjective team
  fixed : ∀ p d, (x.move p).Possible d → d = team p

theorem Both.awake (h : b.Both) (hs : b.Safe) (i : P) :
    ∃ c f, b.pc i = .ask c f := by
  cases he : b.pc i with
  | done d =>
    have h' := hs.unique he (h (!d))
    cases d <;> contradiction
  | ask c f => exact ⟨c, f, rfl⟩

theorem Both.first (h : b.Both) (hs : b.Safe) (d : Bool) :
    ∃ i, (b.move i).Possible d := by
  obtain ⟨l, p, hp⟩ := h d
  cases l with
  | nil =>
    obtain ⟨c, f, hf⟩ := h.awake hs p
    rw [run_nil, hf] at hp
    contradiction
  | cons i l => exact ⟨i, l, p, hp⟩

theorem Both.split (h : b.Both) (hs : b.Safe) (hb : b.Bound n)
    (last : ∀ i, ¬(b.move i).Both) : ∃ team, b.Split team := by
  have someValue (i : P) : ∃ d, (b.move i).Possible d := by
    obtain ⟨d, e⟩ := solo _ i (hb.next i i)
    exact ⟨d, _, i, e⟩
  choose team ht using someValue
  have fixed (i : P) (d : Bool) (hd : (b.move i).Possible d) : d = team i := by
    by_contra hn
    apply last i
    intro w
    have e : w = d ∨ w = team i := by
      cases w <;> cases d <;> cases h : team i <;> simp_all
    rcases e with rfl | rfl
    · exact hd
    · exact ht i
  refine ⟨team, ?_, fixed⟩
  intro d
  obtain ⟨i, hi⟩ := h.first hs d
  exact ⟨i, (fixed _ _ hi).symm⟩

theorem Split.opponent (h : b.Split team) (p : P) : ∃ q, team p ≠ team q := by
  obtain ⟨q, hq⟩ := h.onto (!team p)
  exact ⟨q, by simp only [hq]; cases team p <;> decide⟩

theorem Split.active (h : b.Split team) (p : P) : ∃ c f, b.pc p = .ask c f := by
  cases e : b.pc p with
  | ask c f => exact ⟨c, f, rfl⟩
  | done d =>
    have t (i : P) := h.fixed i d ⟨[], p, keep e i⟩
    obtain ⟨q, hq⟩ := h.opponent p
    exact (hq ((t p).symm.trans (t q))).elim

/-- Continuations sharing memory and a single process's local tree share an outcome by solo
execution. -/
theorem common (hm : x.mem = y.mem) (he : x.pc p = y.pc p) (h : (x.pc p).Short n) :
    ∃ d, x.Possible d ∧ y.Possible d := by
  induction n generalizing x y with
  | zero =>
    cases e : x.pc p with
    | done d => exact ⟨d, ⟨[], p, e⟩, [], p, he.symm.trans e⟩
    | ask => simp [e, Tree.Short] at h
  | succ n ih =>
    cases e : x.pc p with
    | done d => exact ⟨d, ⟨[], p, e⟩, [], p, he.symm.trans e⟩
    | ask c f =>
      have ey := he.symm.trans e
      rw [e] at h
      have m : (x.move p).mem = (y.move p).mem := by rw [moved e, moved ey]; simp [hm]
      have s : (x.move p).pc p = (y.move p).pc p := by rw [moved e, moved ey]; simp [hm]
      obtain ⟨d, dx, dy⟩ := ih m s
        (by rw [moved e]; simp only [update_self]; exact h.tail _)
      exact ⟨d, dx.of_next, dy.of_next⟩

theorem Split.same {f : c.Result → Tree P K Bool} {g : d'.Result → Tree P K Bool}
    (h : b.Split team) (hb : b.Bound n) (ht : team p ≠ team q)
    (hp : b.pc p = .ask c f) (hq : b.pc q = .ask d' g) :
    c.genuine p ∧ d'.genuine q ∧ c.target = d'.target ∧ c.target ≠ none := by
  have pq : p ≠ q := ne_of_apply_ne team ht
  have hp' := (other (x := b) pq).trans hp
  have hq' := (other (x := b) pq.symm).trans hq
  rcases Call.classify b.mem p c q d' with w | w | ⟨w, z⟩ | h'
  · have hm : ((b.move p).move q).mem = (b.move q).mem := by
      rw [moved hq', moved hq, moved hp]; exact congrArg Prod.fst w
    have he : ((b.move p).move q).pc q = (b.move q).pc q := by
      rw [moved hq', moved hq, moved hp]
      simp only [update_self]; exact congrArg g (congrArg Prod.snd w)
    obtain ⟨d, u, v⟩ := common hm he ((hb.next p).next q q)
    exact (ht ((h.fixed p d u.of_next).symm.trans (h.fixed q d v))).elim
  · have hm : ((b.move q).move p).mem = (b.move p).mem := by
      rw [moved hp', moved hp, moved hq]; exact congrArg Prod.fst w
    have he : ((b.move q).move p).pc p = (b.move p).pc p := by
      rw [moved hp', moved hp, moved hq]
      simp only [update_self]; exact congrArg f (congrArg Prod.snd w)
    obtain ⟨d, u, v⟩ := common hm he ((hb.next q).next p p)
    exact (ht ((h.fixed p d v).symm.trans (h.fixed q d u.of_next))).elim
  · have hm : ((b.move p).move q).mem = ((b.move q).move p).mem := by
      rw [moved hq', moved hp', moved hq, moved hp]; exact w
    have he : ((b.move p).move q).pc q = ((b.move q).move p).pc q := by
      rw [other pq.symm, moved hq', moved hq, moved hp]
      simp only [update_self]; exact congrArg g z
    obtain ⟨d, u, v⟩ := common hm he ((hb.next p).next q q)
    exact (ht ((h.fixed p d u.of_next).symm.trans (h.fixed q d v.of_next))).elim
  · exact h'

/-- At a critical split of bounded trees, every process is poised to invoke the same shared
object instance `i : K.Id`. -/
theorem Split.location (h : b.Split team) (hb : b.Bound n) :
    ∃ i : K.Id, ∀ p : P, ∃ a f, b.pc p = .ask (.use i a) f := by
  choose c f hf using h.active
  obtain ⟨p, hp⟩ := h.onto false
  obtain ⟨q, hq⟩ := h.onto true
  have allp (j : P) :
      (c j).genuine j ∧ (c j).target = (c p).target ∧ (c j).target ≠ none := by
    by_cases hj : team j = team p
    · have h₁ := h.same hb (show team j ≠ team q by simp [hj, hp, hq]) (hf j) (hf q)
      have h₂ := h.same hb (show team q ≠ team p by simp [hp, hq]) (hf q) (hf p)
      exact ⟨h₁.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2⟩
    · have h₁ := h.same hb hj (hf j) (hf p)
      exact ⟨h₁.1, h₁.2.2⟩
  cases e : (c p).target with
  | none => exact ((allp p).2.2 e).elim
  | some slot =>
    cases slot with
    | inl j =>
      have u := (allp j).1
      have v := (allp j).2.1.trans e
      generalize c j = w at u v
      cases w <;> simp [Call.target, Call.genuine] at u v
      exact (u v.symm).elim
    | inr i =>
      refine ⟨i, fun j => ?_⟩
      have h' : ∀ (c : Call P K) (f : c.Result → Tree P K Bool),
          c.target = some (.inr i) → b.pc j = .ask c f →
          ∃ a f, b.pc j = .ask (.use i a) f := by
        intro c f h₁ h₂
        cases c <;> simp [Call.target] at h₁
        subst i
        exact ⟨_, _, h₂⟩
      exact h' _ _ ((allp j).2.1.trans e) (hf j)

end Config

/-- Finite schedule tape recording at most one atomic call per time slot. -/
structure Tape (P : Type) (K : Kit) where
  len : ℕ
  evt : ℕ → Option (P × Call P K)
  mem : ℕ → Memory P K
  step : ∀ t, t < len → mem (t + 1) = match evt t with
    | none => mem t
    | some (p, c) => (c.eval p (mem t)).1

namespace Tape

open scoped Classical

variable {L : Tape P K} {p : P} {t a b : ℕ} {x : Tree P K D} {d : D} {α : Type}
  {tag : Call P K → Option α} {R S : α → Prop}

/-- Process `p` executes atomic call `c` at slot `t < L.len` on tape `L`. -/
def At (L : Tape P K) (p : P) (t : ℕ) (c : Call P K) : Prop :=
  t < L.len ∧ L.evt t = some (p, c)

/-- Process `p` executes no atomic call on tape `L` during the half-open slot interval `[a, b)`. -/
def Quiet (L : Tape P K) (p : P) (a b : ℕ) : Prop :=
  ∀ t, a ≤ t → t < b → ∀ c, ¬L.At p t c

/-- Reply returned to process `p` by evaluating `c` against `L.mem t`. -/
noncomputable def answer (L : Tape P K) (p : P) (t : ℕ) (c : Call P K) : c.Result :=
  (c.eval p (L.mem t)).2

/-- Process `p` traverses local decision tree `tree` across slot interval `[a, b)` on tape `L` and
terminates with value `d`. -/
inductive Did (L : Tape P K) (p : P) : Tree P K D → ℕ → ℕ → D → Prop
  | done {a b : ℕ} (d : D) (hab : a ≤ b) (h : L.Quiet p a b) :
      Did L p (.done d) a b d
  | ask {a b t : ℕ} {c : Call P K} {f : c.Result → Tree P K D} {d : D}
      (hat : a ≤ t) (ht : L.At p t c) (h : L.Quiet p a t)
      (rest : Did L p (f (L.answer p t c)) (t + 1) b d) :
      Did L p (.ask c f) a b d

theorem Did.le (h : L.Did p x a b d) : a ≤ b := by
  induction h with
  | done _ h _ => exact h
  | ask _ _ _ _ ih => omega

theorem Did.step {c : Call P K} {f : c.Result → Tree P K D}
    (h : L.Did p (.ask c f) a b d) :
    ∃ t, a ≤ t ∧ t < b ∧ L.At p t c ∧ L.Quiet p a t ∧
      L.Did p (f (L.answer p t c)) (t + 1) b d := by
  cases h with
  | ask ha ht h rest => exact ⟨_, ha, rest.le, ht, h, rest⟩

theorem Did.ret {e : D} (h : L.Did p (.done e) a b d) :
    e = d ∧ L.Quiet p a b := by
  cases h with
  | done _ _ h => exact ⟨rfl, h⟩

theorem Did.split {g : D → Tree P K E} {e : E}
    (h : L.Did p (x.bind g) a b e) :
    ∃ d k, L.Did p x a k d ∧ L.Did p (g d) k b e := by
  induction x generalizing a with
  | done d =>
    exact ⟨d, a, .done _ le_rfl (by intro t ht he; omega), h⟩
  | ask c f ih =>
    rw [Tree.bind_ask] at h
    obtain ⟨t, hat, _, ht, hq, h'⟩ := h.step
    obtain ⟨d, k, hk, he⟩ := ih _ h'
    exact ⟨d, k, .ask hat ht hq hk, he⟩

theorem Did.descend (h : L.Did p x (a + 1) b d) (hq : L.Quiet p a (a + 1)) :
    L.Did p x a b d := by
  have join (t : ℕ) (q : L.Quiet p (a + 1) t) : L.Quiet p a t := by
    intro k h1 h2
    by_cases h : k = a
    · exact hq k h1 (by omega)
    · exact q k (by omega) h2
  cases h with
  | done _ _ h => exact .done _ (by omega) (join _ h)
  | ask _ h q r => exact .ask (by omega) h (join _ q) r

/-- Interval `[a, b)` contains all of process `p`'s events carrying tags in `R`. -/
def Own (L : Tape P K) (p : P) (tag : Call P K → Option α) (R : α → Prop)
    (a b : ℕ) : Prop :=
  ∀ t c, L.At p t c → ∀ j, tag c = some j → R j → a ≤ t ∧ t < b

theorem Did.uses (h : L.Did p x a b d) (hu : x.Uses tag R)
    {t : ℕ} {c : Call P K} (ht : L.At p t c) (hl : a ≤ t) (hr : t < b)
    {j : α} (e : tag c = some j) : R j := by
  induction h with
  | done _ _ h => exact (h t hl hr c ht).elim
  | @ask a b s u f d h' hs q _ ih =>
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · exact (q _ hl hlt _ ht).elim
    · obtain rfl : c = u := (Prod.mk.inj (Option.some.inj (ht.2.symm.trans hs.2))).2
      exact hu.1 _ e
    · exact ih (hu.2 _) hgt hr

/-- Process `p` traverses `x` across `[a, b)` with output `d` while `[a, b)` owns all of `p`'s
events carrying tags in `R`. -/
structure Part (L : Tape P K) (p : P) (tag : Call P K → Option α) (R : α → Prop)
    (x : Tree P K D) (a b : ℕ) (d : D) : Prop where
  did : L.Did p x a b d
  own : L.Own p tag R a b

theorem Part.split {g : D → Tree P K E} {e : E}
    (h : L.Part p tag (fun j => R j ∨ S j) (x.bind g) a b e)
    (hx : x.Uses tag R) (hg : ∀ d, (g d).Uses tag S)
    (disj : ∀ j, R j → S j → False) :
    ∃ d k, L.Part p tag R x a k d ∧ L.Part p tag S (g d) k b e := by
  obtain ⟨d, k, h₁, h₂⟩ := h.did.split
  refine ⟨d, k, ⟨h₁, ?_⟩, h₂, ?_⟩
  · intro t c ht j e hr
    obtain ⟨hl, hu⟩ := h.own t c ht j e (.inl hr)
    refine ⟨hl, lt_of_not_ge fun hk => ?_⟩
    exact disj j hr (h₂.uses (hg d) ht hk hu e)
  · intro t c ht j e hs
    obtain ⟨hl, hu⟩ := h.own t c ht j e (.inr hs)
    refine ⟨le_of_not_gt fun hk => ?_, hu⟩
    exact disj j (h₁.uses hx ht hl hk e) hs

theorem At.unique {t : ℕ} {q : P} {c d : Call P K}
    (h : L.At p t c) (h' : L.At q t d) : p = q ∧ c = d :=
  Prod.mk.inj (Option.some.inj (h.2.symm.trans h'.2))

end Tape

namespace Config

open scoped Classical

variable {x : Config P K D} {l : List P} {out : P → D}

/-- Every process in configuration `x` has terminated at `.done`. -/
def Finished (x : Config P K D) : Prop := ∀ p, ∃ d, x.pc p = .done d

theorem bound_run {n : ℕ} (h : x.Bound n) (l : List P) : (x.run l).Bound n := by
  induction l generalizing x with
  | nil => exact h
  | cons j l hh => exact hh (h.next _)

theorem finish [Fintype P] {n : ℕ} (h : x.Bound n) :
    ∃ l : List P, (x.run l).Finished := by
  suffices ∀ s : Finset P, ∃ l : List P, ∀ p ∈ s, ∃ d, (x.run l).pc p = .done d by
    obtain ⟨l, hl⟩ := this Finset.univ
    exact ⟨l, fun p => hl p (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨[], by simp⟩
  | @insert p s _ ih =>
    let r := List.replicate n p
    obtain ⟨l, hl⟩ := ih (bound_run h r)
    refine ⟨r ++ l, ?_⟩
    rw [run_append]
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · obtain ⟨d, hd⟩ := x.solo q (h q)
      exact ⟨d, retain hd _⟩
    · exact hl q hq'

/-- Atomic call issued at step `t` of finite schedule `l` from `x` (`none` if `t ≥ l.length` or
`l[t]` is already `.done`). -/
noncomputable def event (x : Config P K D) (l : List P) (t : ℕ) : Option (P × Call P K) :=
  if h : t < l.length then
    match (x.run (l.take t)).pc l[t] with
    | .done _ => none
    | .ask c _ => some (l[t], c)
  else none

theorem run_succ (x : Config P K D) (l : List P) {t : ℕ} (h : t < l.length) :
    x.run (l.take (t + 1)) = (x.run (l.take t)).move l[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, run_append]
  rfl

/-- Execution `Tape` induced by running finite schedule `l` from configuration `x`. -/
noncomputable def tape (x : Config P K D) (l : List P) : Tape P K where
  len := l.length
  evt := x.event l
  mem t := (x.run (l.take t)).mem
  step t h := by
    rw [run_succ x l h, event, dite_eq_left h]
    cases e : (x.run (l.take t)).pc l[t] with
    | done => rw [frozen e]
    | ask => rw [moved e]

theorem did (he : ∀ p, (x.run l).pc p = .done (out p)) (p : P) :
    (x.tape l).Did p (x.pc p) 0 l.length (out p) := by
  let L := x.tape l
  suffices ∀ k t, t + k = l.length →
      L.Did p ((x.run (l.take t)).pc p) t l.length (out p) from
    by simpa [L] using this l.length 0 (by simp)
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [Nat.add_zero] at ht
    subst t
    rw [List.take_length, he]
    exact .done _ le_rfl (by intro _ _ _; omega)
  | succ k ih =>
    intro t h
    have lt : t < l.length := by omega
    have r := ih (t + 1) (by omega)
    rw [run_succ _ _ lt] at r
    have ev : L.evt t = match (x.run (l.take t)).pc l[t] with
      | .done _ => none
      | .ask c _ => some (l[t], c) := by simp [L, tape, event, lt]
    by_cases e : p = l[t]
    · cases hv : (x.run (l.take t)).pc l[t] with
      | done =>
        rw [frozen hv] at r
        apply r.descend
        intro j hj hk c hc
        obtain rfl : j = t := by omega
        rw [hv] at ev; have e' := hc.2; rw [ev] at e'; contradiction
      | ask c f =>
        rw [moved hv, ← e] at r
        simp only [update_self] at r
        rw [hv, ← e] at ev
        rw [← e] at hv
        rw [hv]
        exact .ask le_rfl ⟨lt, ev⟩ (by intro j hj hk; omega) r
    · rw [other e] at r
      apply r.descend
      intro j hj hk c hc
      obtain rfl : j = t := by omega
      have h' := hc.2
      rw [ev] at h'
      split at h' <;> simp_all

end Config

/-- Binary consensus decision-tree protocol with initial shared memory and per-process binary
input code. -/
structure Protocol (P : Type) (K : Kit) where
  mem : Memory P K
  code : P → Bool → Tree P K Bool

namespace Protocol

/-- Initial configuration of `M` on binary input assignment `u`. -/
def start (M : Protocol P K) (u : P → Bool) : Config P K Bool :=
  ⟨M.mem, fun i => M.code i (u i)⟩

end Protocol

end TruthMines.Core.Distributed.SharedMemory
