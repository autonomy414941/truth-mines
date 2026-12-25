module

public import TruthMines.Results.TwoRegisters.Collect

/-!
# A left-slot stamp cannot recur after an overwrite

Each stamp in memory is older than its writer's next ticket.
Thus if an earlier and a later read agree in stamp, all intervening
values in the left slot coincide with the earlier read.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Trace

variable {V S D : Type} (E : Trace V S D) {t u v : ℕ} {i : Name} {a : Word V}

theorem tickets (i : Name) (t : ℕ) :
    (E.thread i t).ticket ≤ (E.thread i (t+1)).ticket := by
  by_cases h : E.schedule t = some i
  · have m := move h
    change _ ≤ ((E.state (t+1)).pc i).ticket
    generalize E.state (t+1) = y at m ⊢
    cases m <;> simp [State.change,confirm,thread]
  rw [still h]

theorem left_step (t : ℕ) :
    E.mem (t+1) .left = E.mem t .left ∨
    ∃ i, (E.mem (t+1) .left).stamp = some (i,(E.thread i t).ticket) ∧
      (E.thread i t).ticket < (E.thread i (t+1)).ticket := by
  cases hs : E.schedule t with
  | none => left; unfold mem; rw [tick,hs]; rfl
  | some i =>
    have m := move hs
    unfold mem thread
    generalize E.state (t+1) = y at m ⊢
    cases m with
    | @post j v s op =>
      cases j
      · right; exact ⟨i,rfl,by simp [State.change,thread]⟩
      left; rfl
    | _ => left; rfl

theorem older (t : ℕ) (i : Name) (n : ℕ)
    (h : (E.mem t .left).stamp = some (i,n)) : n < (E.thread i t).ticket := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    obtain e|⟨j,e,lt⟩ := E.left_step t
    · rw [e] at h
      exact (ih h).trans_le (E.tickets i t)
    rw [e] at h
    cases h
    exact lt

variable {E}

/-- Go back one step from a later occurrence of a previously seen stamp. -/
theorem rewind (h : t ≤ u)
    (eq : (E.mem (u+1) .left).stamp = (E.mem t .left).stamp) :
    E.mem (u+1) .left = E.mem u .left := by
  obtain e|⟨i,e,hi⟩ := E.left_step u
  · exact e
  have g := E.older t i _ (eq.symm.trans e)
  have f : (E.thread i t).ticket ≤ (E.thread i u).ticket := by
    clear e eq g hi
    induction u, h using Nat.le_induction with
    | base => exact le_rfl
    | succ u _ ih => exact ih.trans (E.tickets i u)
  exact (g.not_ge f).elim

theorem stable (h : t ≤ v) (h' : v ≤ u)
    (eq : (E.mem u .left).stamp = (E.mem t .left).stamp) :
    E.mem v .left = E.mem t .left := by
  have go (s : ℕ) (le : t ≤ s)
      (e : (E.mem s .left).stamp = (E.mem t .left).stamp) :
      ∀ w, t ≤ w → w ≤ s → E.mem w .left = E.mem t .left := by
    induction s, le using Nat.le_induction with
    | base => intro w hw he; rw [le_antisymm he hw]
    | succ s hs ih =>
      have same := rewind hs e
      rw [same] at e
      intro w hw he
      by_cases last : w = s+1
      · rw [last,same,ih e s hs le_rfl]
      exact ih e w hw (by omega)
  exact go u (h.trans h') eq v h h'

theorem sampled (h : (E.thread i t).phase = .one a) :
    ∃ u ≤ t, E.mem u .left = a := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases hs : E.schedule t = some i
    · have m := move hs
      change ((E.state (t+1)).pc i).phase = _ at h
      generalize E.state (t+1) = y at m h
      cases m with
      | done _ =>
        obtain ⟨u,hu,he⟩ := ih h
        exact ⟨u,by omega,he⟩
      | first _ _ =>
        simp only [State.change,Function.update_self,Phase.one.injEq] at h
        exact ⟨t,by omega,h⟩
      | _ => simp [State.change,confirm] at h
    rw [still hs] at h
    obtain ⟨u,hu,he⟩ := ih h
    exact ⟨u,by omega,he⟩

end TruthMines.Results.TwoRegisters.Trace
