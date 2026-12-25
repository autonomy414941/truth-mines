module

public import TruthMines.Results.TwoRegisters.Linearize

/-!
# Safety and progress through the scan implementation

Under the scheduling hypothesis the projected schedule must eventually
be idle. Otherwise a process would be selected infinitely often in the
abstract execution, where the progress hypothesis makes it terminate.
But the projection never selects a terminated process.

In particular, writes cease. Four more physical steps of a nonterminal
process would then suffice to include a middle read whose check succeeds,
even starting with a partially completed scan.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

variable {V S D : Type} {M : Machine V S D}

theorem Machine.terminal {input : Name → D} {σ : Schedule} {i : Name} {d : D} {t u : ℕ}
    (h : M.next i ((M.run input σ t).pc i) = .done d) (le : t ≤ u) :
    M.next i ((M.run input σ u).pc i) = .done d := by
  induction u, le using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    rw [Machine.run]
    cases σ u with
    | none => exact ih
    | some j =>
      by_cases e : i = j
      · subst j; simp only [Machine.step,ih]
      simp only [Machine.step]
      split <;> simp [State.change,e,ih]

theorem Machine.compile_safe {k : ℕ} (h : M.Safe k) : M.compile.Safe k := by
  intro input σ t
  let E : Trace V S D := ⟨M,input,σ⟩
  obtain ⟨out,hcard,ho⟩ := h input E.projected t
  refine ⟨out,hcard,?_⟩
  intro i d u le hd
  have hc : E.cmd i u = .done d := issued_done.mp hd
  have ha := Trace.view_done hc
  rw [← E.simulates] at ha
  obtain ⟨_,_,earlier⟩ := h input E.projected u
  obtain ⟨_,j,v,hv,hs,e⟩ := earlier i d ha
  exact ⟨(ho i d (Machine.terminal ha le)).1,j,v,hv,Trace.sub hs,e⟩

namespace Trace

variable {E : Trace V S D} {i : Name} {t u : ℕ}

def Quiet (E : Trace V S D) (t : ℕ) := ∀ u ≥ t, E.projected u = none

theorem quiet (h : E.machine.TwoFree) (absent : ∃ l s, ∀ v ≥ s, E.schedule v ≠ some l) :
    ∃ t, E.Quiet t := by
  obtain ⟨l,s,hs⟩ := absent
  have abs' : ∃ l s, ∀ v ≥ s, E.projected v ≠ some l :=
    ⟨l,s,fun v hv he => hs v hv (sub he)⟩
  have fin (i : Name) : ∃ t, ∀ u ≥ t, E.projected u ≠ some i := by
    apply Often.later (p := fun u => E.projected u = some i)
    intro occ
    obtain ⟨t,d,hd⟩ := h E.input E.projected abs' i occ
    obtain ⟨u,hu,he⟩ := occ t
    have hu' := Machine.terminal hd hu
    rw [simulates] at hu'
    exact active he d hu'
  obtain ⟨t,ht⟩ := combine fin
  refine ⟨t,fun u hu => ?_⟩
  cases e : E.projected u with
  | none => rfl
  | some i => exact (ht i u hu e).elim

theorem Quiet.fixed (h : E.Quiet t) (le : t ≤ u) : E.mem u = E.mem t := by
  induction u, le using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    rw [← ih]
    cases hs : E.schedule u with
    | none => unfold mem; rw [tick,hs]; rfl
    | some i =>
      have m := move hs
      unfold mem
      generalize E.state (u+1) = y at m ⊢
      cases m with
      | post op =>
        have e := h u hu
        simp [projected,hs,select,op] at e
      | _ => rfl

def shift (m : Bank (Word V)) : Phase V → Phase V
  | .idle => .one (m .left)
  | .one a => .both a (m .right)
  | .both _ _ => .idle

theorem Quiet.scan (h : E.Quiet t) (le : t ≤ u) (hs : E.schedule u = some i)
    (miss : ∀ d, E.cmd i u ≠ .done d) : ∃ k, E.cmd i u = .scan k := by
  cases op : E.cmd i u with
  | scan k => exact ⟨k,rfl⟩
  | done d => exact (miss d op).elim
  | post _ _ _ =>
    have e := h u le
    simp [projected,hs,select,op] at e

theorem Quiet.shifted (h : E.Quiet t) (le : t ≤ u) (hs : E.schedule u = some i)
    (miss : ∀ d, E.cmd i u ≠ .done d) :
    (E.thread i (u+1)).phase = shift (E.mem t) (E.thread i u).phase := by
  obtain ⟨k,op⟩ := h.scan le hs miss
  rw [← h.fixed le]
  have m := move hs
  change ((E.state (u+1)).pc i).phase = _
  generalize E.state (u+1) = y at m ⊢
  cases m with
  | done e | post e => rw [op] at e; contradiction
  | first _ p | middle _ p | last _ p => simp [State.change,confirm,p,shift]

theorem Quiet.stopped (h : E.Quiet t) (occ : Often (fun t => E.schedule t = some i)) :
    ∃ u d, E.cmd i u = .done d := by
  by_contra! miss
  let ready (u : ℕ) := t ≤ u ∧ E.schedule u = some i
  have more (u : ℕ) (hu : ready u) :
      ∃ v, ready v ∧ (E.thread i v).phase = shift (E.mem t) (E.thread i u).phase := by
    obtain ⟨v,hv,hs,eq,_⟩ := next_time occ (u+1)
    exact ⟨v,⟨hu.1.trans (Nat.le_succ u) |>.trans hv,hs⟩,
      (congrArg Thread.phase eq).trans (h.shifted hu.1 hu.2 (miss u))⟩
  have no (u : ℕ) (hu : ready u) : (E.thread i u).phase ≠ .one (E.mem t .left) := by
    intro eq
    obtain ⟨k,hk⟩ := h.scan hu.1 hu.2 (miss u)
    obtain ⟨v,hv,hs,_,hn⟩ := next_time occ (u+1)
    have ok : E.Checks i (u+1) (E.mem t .left).stamp :=
      ⟨v,hv,hs,hn,by rw [h.fixed (hu.1.trans ((Nat.le_succ _).trans hv))]⟩
    have e := h u hu.1
    simp [projected,hu.2,select,hk,eq,ok] at e
  obtain ⟨a,ha⟩ := show ∃ u, ready u from occ t
  obtain ⟨b,hb,eb⟩ := more _ ha
  obtain ⟨c,hc,ec⟩ := more _ hb
  obtain ⟨d,hd,ed⟩ := more _ hc
  rw [eb] at ec
  rw [ec] at ed
  cases ph : (E.thread i a).phase <;> rw [ph] at eb ec ed
  · exact no _ hb eb
  · exact no _ hd ed
  exact no _ hc ec

end Trace

theorem Machine.compile_free (h : M.TwoFree) : M.compile.TwoFree := by
  intro input σ absent i occ
  let E : Trace V S D := ⟨M,input,σ⟩
  obtain ⟨_,hq⟩ := Trace.quiet (E := E) h absent
  obtain ⟨u,d,hd⟩ := hq.stopped (i := i) occ
  exact ⟨u,d,issued_done.mpr hd⟩

end TruthMines.Results.TwoRegisters
