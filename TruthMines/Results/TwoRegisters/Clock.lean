module

public import TruthMines.Results.TwoRegisters.Execution

/-!
# Round numbers and the writers of observed messages
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

variable {D : Type}

/-- Within a round the estimate is immutable. -/
theorem Visit.clock {i : Name} {s z : Local D} {m : Memory D} (v : Visit i s m z) :
    (z.round = s.round ∧ z.pref = s.pref) ∨ z.round = s.round+1 := by
  cases v
  · exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl ⟨rfl,rfl⟩

namespace Exec

variable [Inhabited D] {E : Exec D} {i k : Name} {t u v r : ℕ} {j : Slot}

theorem clock (E : Exec D) (i : Name) (t : ℕ) :
    (E.rd i (t+1) = E.rd i t ∧ E.val i (t+1) = E.val i t) ∨
      E.rd i (t+1) = E.rd i t + 1 := by
  by_cases e : E.schedule t = some i
  · exact (visit e).clock
  left
  unfold rd val
  rw [still e]
  exact ⟨rfl,rfl⟩

theorem mono (E : Exec D) (i : Name) : Monotone (E.rd i) := by
  apply monotone_nat_of_le_succ
  intro t
  have := E.clock i t
  omega

theorem pos (E : Exec D) (i : Name) (t : ℕ) : 0 < E.rd i t :=
  lt_of_lt_of_le (by rw [rd_zero]; decide) (E.mono i t.zero_le)

theorem val_eq (e : E.rd i u = E.rd i t) : E.val i u = E.val i t := by
  suffices ∀ x y, x ≤ y → E.rd i x = E.rd i y → E.val i y = E.val i x by
    rcases le_total u t with h|h
    · exact (this u t h e).symm
    exact this t u h e.symm
  intro x y le eq
  apply between _ le
  intro n hn hy
  rcases E.clock i n with h|h
  · exact h.2
  have := E.mono i hn
  have := E.mono i (show n+1 ≤ y from hy)
  omega

theorem frozen_step (h : E.op i t = .stopped) : E.loc i (t+1) = E.loc i t := by
  by_cases hs : E.schedule t = some i
  · have g := visit hs
    generalize E.loc i (t+1) = z at g ⊢
    unfold op at h
    cases g <;> simp_all [Stage.Read]
  exact still hs

theorem frozen (h : E.op i t = .stopped) (le : t ≤ u) : E.loc i u = E.loc i t := by
  induction u, le using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [frozen_step (show E.op i n = .stopped by unfold op; rw [ih]; exact h),ih]

theorem stopped (h : E.op i t = .stopped) (le : t ≤ u) : E.op i u = .stopped := by
  unfold op
  rw [frozen h le]
  exact h

theorem Read.bound (h : E.Read i t) (live : E.op i (t+1) ≠ .stopped) :
    ∀ j, (E.mem t j).tag ≤ E.rd i t := by
  have v := visit h.1
  have hr := h.2
  unfold op at live hr
  generalize E.loc i (t+1) = z at v live
  cases v with
  | save _ le | retry _ le _ => exact le
  | normal _ eq => exact fun j => (eq j).le
  | _ => simp_all [Stage.Read,Local.advance]

theorem Normal.next (h : E.Normal i t) :
    E.loc i (t+1) = finish i (E.loc i t) (E.mem t .left) := by
  have v := visit h.1
  have hr := h.2.1
  have he := h.2.2
  unfold op at hr
  unfold rd at he
  generalize E.loc i (t+1) = z at v ⊢
  cases v with
  | retry _ _ miss => exact (miss ⟨he _,he _⟩).elim
  | late _ j gt => exact (not_lt.mpr (he j).le gt).elim
  | _ => simp_all

theorem Normal.inc (h : E.Normal i t) : E.rd i (t+1) = E.rd i t + 1 := by
  unfold rd
  rw [h.next]
  rfl

theorem Normal.unique (h : E.Normal i t) (h' : E.Normal i u)
    (e : E.rd i t = E.rd i u) : t = u := by
  have := h.inc
  have := h'.inc
  rcases lt_trichotomy t u with lt|eq|gt
  · have := E.mono i (show t+1 ≤ u from lt); omega
  · exact eq
  have := E.mono i (show u+1 ≤ t from gt); omega

/-- The last event of the specified kind strictly before u. -/
theorem last_before {p : ℕ → Prop} (hu : ∃ t, t < u ∧ p t) :
    ∃ t, t < u ∧ p t ∧ ∀ v, t < v → v < u → ¬p v := by
  classical
  induction u with
  | zero => obtain ⟨t,h,_⟩ := hu; omega
  | succ u ih =>
    by_cases h : p u
    · exact ⟨u,by omega,h,fun _ hv hv' => by omega⟩
    obtain ⟨t,ht,hp⟩ := hu
    have ne : t ≠ u := fun e => h (e ▸ hp)
    obtain ⟨a,ha,hs,hb⟩ := ih ⟨t,by omega,hp⟩
    refine ⟨a,by omega,hs,?_⟩
    intro v hv h'
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h') with hl|rfl
    · exact hb v hv hl
    exact h

theorem writer (h : 0 < (E.mem t j).tag) :
    ∃ i u, u < t ∧ E.Post j i u ∧ E.mem t j = (E.loc i u).message i ∧
      ∀ v, u < v → v < t → ¬∃ k, E.Post j k v := by
  classical
  have ex : ∃ u, u < t ∧ ∃ i, E.Post j i u := by
    by_contra hn
    have e : E.mem t j = E.mem 0 j :=
      mem_same t.zero_le fun v _ hv hp => hn ⟨v,hv,hp⟩
    rw [e,tag_zero] at h
    exact lt_irrefl _ h
  obtain ⟨u,hu,⟨i,hi⟩,hl⟩ := last_before ex
  exact ⟨i,u,hu,hi,(mem_same hu hl).trans hi.after,hl⟩

theorem source (h : 0 < (E.mem t j).tag) :
    ∃ u, u < t ∧ E.Post j (E.mem t j).owner u ∧
      E.rd (E.mem t j).owner u = (E.mem t j).tag ∧
      E.val (E.mem t j).owner u = (E.mem t j).val := by
  obtain ⟨i,u,hu,hi,e,_⟩ := writer h
  rw [e]
  exact ⟨u,hu,hi,rfl,rfl⟩

theorem saved (h : (E.buf i t).tag > 0) :
    ∃ u < t, E.buf i t = E.mem u .right := by
  induction t with
  | zero => exact (Nat.lt_irrefl 0 h).elim
  | succ t ih =>
    by_cases e : E.buf i (t+1) = E.buf i t
    · rw [e] at h ⊢
      obtain ⟨u,hu,g⟩ := ih h
      exact ⟨u,by omega,g⟩
    refine ⟨t,by omega,?_⟩
    by_cases hs : E.schedule t = some i
    · have v := visit hs
      unfold buf at e ⊢
      generalize E.loc i (t+1) = z at v e ⊢
      cases v <;> simp_all [finish,Local.advance,Local.atStage]
    unfold buf at e
    rw [still hs] at e
    exact (e rfl).elim

end Exec

end TruthMines.Results.TwoRegisters
