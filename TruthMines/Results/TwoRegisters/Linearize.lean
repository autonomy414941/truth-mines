module

public import TruthMines.Results.TwoRegisters.Projection

/-!
# The projected execution simulates the ordinary-register execution

The first read and the final check are silent. The middle read either
stutters or takes exactly the abstract scan step. A write takes exactly
the abstract post step.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Trace

variable {V S D : Type} {E : Trace V S D} {t : ℕ} {i : Name}

theorem changed {s : S} {m : Bank V} (hs : E.schedule t = some i)
    (hm : ∀ j, (E.mem (t+1) j).data = m j) (hv : E.view i (t+1) = s) :
    E.shadow (t+1) = (E.shadow t).change i s m := by
  unfold shadow State.change
  congr 1
  · exact funext hm
  funext l
  by_cases e : l = i
  · simp [e,hv]
  rw [Function.update_of_ne e]
  exact view_rest (fun h => e (Option.some.inj (h.symm.trans hs)))

theorem stutter (hs : E.schedule t = some i) (hm : E.mem (t+1) = E.mem t)
    (hv : E.view i (t+1) = E.view i t) : E.shadow (t+1) = E.shadow t := by
  rw [changed (m := (E.shadow t).mem) hs (fun j => by rw [hm]; rfl) hv]
  change ((E.shadow t).change i ((E.shadow t).pc i) (E.shadow t).mem) = E.shadow t
  simp [State.change]

theorem view_idle (p : (E.thread i t).phase = .idle) : E.view i t = (E.thread i t).code := by
  unfold view
  cases E.cmd i t <;> simp [p]

theorem shadow_step (E : Trace V S D) (t : ℕ) :
    E.shadow (t+1) = E.machine.step (E.shadow t) (E.projected t) := by
  classical
  cases hs : E.schedule t with
  | none =>
    have same : E.mem (t+1) = E.mem t := by unfold mem; rw [tick,hs]; rfl
    simp only [projected,hs,Option.bind_none,Machine.step,shadow,same]
    exact congrArg (State.mk _) (funext fun l => view_rest (i := l) (by simp [hs]))
  | some i =>
    have m := move hs
    generalize eq : E.state (t+1) = y at m
    simp only [projected,hs,Option.bind_some,select]
    cases m with
    | done op =>
      simp only [op,Machine.step]
      apply stutter hs (by unfold mem; rw [eq])
      have th : E.thread i (t+1) = E.thread i t := congrArg (fun c => c.pc i) eq
      have cmd' : E.cmd i (t+1) = E.cmd i t := by simp only [cmd,th]
      simp only [view,cmd',op,th]
    | @post j v s op =>
      have vi : E.view i t = (E.thread i t).code := by simp only [view,op]
      have hp : E.machine.next i ((E.shadow t).pc i) = .post j v s := by
        simp only [shadow,vi]; exact op
      simp only [op,Machine.step,hp]
      apply changed hs
      · intro l
        change (((E.state (t+1)).mem l).data) = _
        rw [eq]
        by_cases e : l = j
        · simp [State.change,e]
        simp [State.change,e,shadow]
      have p : (E.thread i (t+1)).phase = .idle := by simp [thread,eq,State.change]
      rw [view_idle p]
      simp [thread,eq,State.change]
    | first op p =>
      simp only [op,p,Machine.step]
      apply stutter hs (by unfold mem; rw [eq]; rfl)
      have th : E.thread i (t+1) =
          {(E.thread i t) with phase := .one (E.mem t .left)} := by
        simp only [thread,eq,State.change,Function.update_self]
      have cmd' : E.cmd i (t+1) = E.cmd i t := by simp only [cmd,th]
      simp only [view,cmd',op,th,p]
    | @middle k a op p =>
      have th : E.thread i (t+1) =
          {(E.thread i t) with phase := .both a (E.mem t .right)} := by
        simp only [thread,eq,State.change,Function.update_self]
      have cmd' : E.cmd i (t+1) = E.cmd i t := by simp only [cmd,th]
      have vi : E.view i t = (E.thread i t).code := by simp only [view,op,p]
      have hp : E.machine.next i ((E.shadow t).pc i) = .scan k := by
        simp only [shadow,vi]; exact op
      have hm : E.mem (t+1) = E.mem t := by unfold mem; rw [eq]; rfl
      by_cases good : E.Checks i (t+1) a.stamp
      · simp only [op,p,ite_eq_left good,Machine.step,hp]
        apply changed hs
        · intro j; rw [hm]; rfl
        simp only [view,cmd',op,th,ite_eq_left good,snapshot p good]
        rfl
      simp only [op,p,ite_eq_right good,Machine.step]
      apply stutter hs hm
      simp only [view,cmd',op,th,p,ite_eq_right good]
    | @last k a b op p =>
      simp only [op,p,Machine.step]
      apply stutter hs (by unfold mem; rw [eq]; rfl)
      have th : E.thread i (t+1) = confirm (E.thread i t) k a b (E.mem t .left) := by
        simp only [thread,eq,State.change,Function.update_self]
      rw [view_idle (show (E.thread i (t+1)).phase = .idle by rw [th]; rfl)]
      simp only [th,confirm,view,op,p]
      exact if_congr (checks_now hs _).symm rfl rfl

theorem simulates (E : Trace V S D) (t : ℕ) :
    E.machine.run E.input E.projected t = E.shadow t := by
  induction t with
  | zero =>
    unfold shadow
    rw [Machine.run]
    congr 1
    funext i
    exact (view_idle (E := E) (i := i) (t := 0) rfl).symm
  | succ t ih => rw [Machine.run,ih,shadow_step]

end TruthMines.Results.TwoRegisters.Trace
