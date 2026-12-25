module

public import TruthMines.Results.TwoRegisters.Model

/-!
# A finite budget after every prefix

The suffix in which a given name is absent has finite branching.
Delete idle steps and steps of processes that have already returned.
Unbounded length would give an infinite path of actual steps by
at most two processes, contradicting the progress condition.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Protocol

variable {V S D : Type} {M : Protocol V S D} {a : Name}
  {c : State V S} {m n : ℕ}

theorem Budget.more (h : M.Budget a n c) : M.Budget a (n+1) c := by
  induction n generalizing c with
  | zero =>
    intro i ne active
    obtain ⟨d,hd⟩ := h i ne
    exact (active d hd).elim
  | succ n ih => exact fun i ne active => ih (h i ne active)

theorem Budget.mono (h : M.Budget a n c) (le : n ≤ m) : M.Budget a m c := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.more

def Long (M : Protocol V S D) (a : Name) (c : State V S) := ¬ ∃ n, M.Budget a n c

theorem Long.follow (h : M.Long a c) :
    ∃ i, i ≠ a ∧ (∀ d, M.next i (c.pc i) ≠ .done d) ∧ M.Long a (M.step c (some i)) := by
  by_contra! no
  have limits (i : Name) : ∃ t, ∀ u ≥ t, i ≠ a → (∀ d, M.next i (c.pc i) ≠ .done d) →
      M.Budget a u (M.step c (some i)) := by
    by_cases active : i ≠ a ∧ ∀ d, M.next i (c.pc i) ≠ .done d
    · have e := no i active.1 active.2
      unfold Long at e
      obtain ⟨t,ht⟩ := not_not.mp e
      exact ⟨t,fun _ le _ _ => ht.mono le⟩
    exact ⟨0,fun _ _ ne und => (active ⟨ne,und⟩).elim⟩
  obtain ⟨n,hn⟩ := combine limits
  exact h ⟨n+1,fun i => hn i n le_rfl⟩

theorem terminal {input : Name → D} {σ : Schedule} {i : Name} {d : D} {t u : ℕ}
    (h : M.next i ((M.run input σ t).pc i) = .done d) (le : t ≤ u) :
    M.next i ((M.run input σ u).pc i) = .done d := by
  induction u, le using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    rw [run]
    cases σ u with
    | none => exact ih
    | some j =>
      by_cases e : i = j
      · subst j; simp only [step,ih]
      simp only [step]
      split <;> simp [State.change,e,ih]

theorem TwoFree.bounded (h : M.TwoFree) : M.Bounded := by
  classical
  intro input σ t a
  by_contra bad
  have pick (c : State V S) : ∃ i, M.Long a c →
      i ≠ a ∧ (∀ d, M.next i (c.pc i) ≠ .done d) ∧ M.Long a (M.step c (some i)) := by
    by_cases e : M.Long a c
    · obtain ⟨i,hi⟩ := e.follow
      exact ⟨i,fun _ => hi⟩
    exact ⟨a,fun e' => (e e').elim⟩
  let f (c : State V S) := Classical.choose (pick c)
  let path : ℕ → State V S := Nat.rec (M.run input σ t) (fun _ c => M.step c (some (f c)))
  let τ : Schedule := fun u => if u < t then σ u else some (f (path (u-t)))
  have pre (u : ℕ) (hu : u ≤ t) : M.run input τ u = M.run input σ u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [run,run,ih (by omega),show τ u = σ u by simp [τ,show u < t by omega]]
  have sch (n : ℕ) : τ (t+n) = some (f (path n)) := by simp [τ]
  have post (n : ℕ) : M.run input τ (t+n) = path n ∧ M.Long a (path n) := by
    induction n with
    | zero => exact ⟨pre t le_rfl,bad⟩
    | succ n ih =>
      refine ⟨?_,(Classical.choose_spec (pick (path n)) ih.2).2.2⟩
      rw [← Nat.add_assoc,run,ih.1,sch]
  have each (u : ℕ) (hu : t ≤ u) :
      ∃ i, τ u = some i ∧ i ≠ a ∧ ∀ d, M.next i ((M.run input τ u).pc i) ≠ .done d := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hu
    have e := Classical.choose_spec (pick (path n)) (post n).2
    rw [(post n).1]
    exact ⟨_,sch n,e.1,e.2.1⟩
  have miss : ∃ i s, ∀ u ≥ s, τ u ≠ some i := by
    refine ⟨a,t,fun u hu => ?_⟩
    obtain ⟨i,hi,ne,_⟩ := each u hu
    exact fun e => ne (Option.some.inj (hi.symm.trans e))
  have later (i : Name) : ∃ s, ∀ u ≥ s, τ u = some i →
      ∃ d, M.next i ((M.run input τ u).pc i) = .done d := by
    by_cases occ : Often (fun u => τ u = some i)
    · obtain ⟨s,d,hd⟩ := h input τ miss i occ
      exact ⟨s,fun u hu _ => ⟨d,terminal hd hu⟩⟩
    obtain ⟨s,hs⟩ := Often.later occ
    exact ⟨s,fun u hu he => (hs u hu he).elim⟩
  obtain ⟨s,hs⟩ := combine later
  obtain ⟨i,hi,_,no⟩ := each (t+s) (by omega)
  obtain ⟨d,hd⟩ := hs i _ (by omega) hi
  exact no d hd

end TruthMines.Results.TwoRegisters.Protocol
