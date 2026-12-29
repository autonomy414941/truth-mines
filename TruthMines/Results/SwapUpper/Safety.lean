module

public import TruthMines.Results.SwapUpper.Confidence

/-!
# Safety over all finite schedules

At a return we obtain a participating owner and a persistent bound
on distance to the chosen word. In any continuation the same word
is still protected. Two distinct protected words would violate the
separation of the code.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

variable {B : Book n q l} {a : Input n q} {c c' : Config n q l}
  {u w : Bank n l} {x y : Addr n l} {s : Phase n q l}

variable {p : List (Fin n)}

theorem Event.new_return (h : Event B a c i c') (out : c'.pc j = .done v) :
    c.pc j = .done v ∨ ∃ u, c.pc i = .scan [] u ∧ c.flags i = false ∧
      count u = 6*n+1 ∧ v = B.decode (a i) u := by
  by_cases ne : j = i
  · subst j
    cases h with
    | idle => exact .inl out
    | clean p e plan =>
      right
      cases plan with
      | more | less | change => simp [flag] at out
      | endRun full => exact ⟨_,p,e,full,by simpa [flag] using out.symm⟩
    | _ => simp [flag,raw,fresh] at out
  exact .inl ((h.other ne).symm.trans out)

theorem protected_return (B : Book n q l) (a : Input n q) (p : List (Fin n))
    (out : (B.machine.run a p).pc j = .done v) :
    Locked B v (B.machine.run a p) ∧ ∃ r ∈ p, a r = v := by
  induction p using List.reverseRecOn with
  | nil => simp [Protocol.run,Book.machine,fresh] at out
  | append_singleton p i ih =>
    have step : B.machine.run a (p ++ [i]) = B.machine.step a (B.machine.run a p) i :=
      List.foldl_append
    rw [step] at out ⊢
    have h := event B a (B.machine.run a p) i
    have ok := accurate B a p
    have g := h.effect ok
    rcases h.new_return out with prev|⟨u,scan,clean,full,rfl⟩
    · obtain ⟨lock,r,hr,own⟩ := ih prev
      exact ⟨lock.step g,r,List.mem_append_left _ hr,own⟩
    obtain ⟨lock,r,hr,own⟩ := (evidence B a p).returned full (ok.final scan clean) (a i)
    exact ⟨lock.step g,r,List.mem_append_left _ hr,own⟩

theorem done_state (h : B.machine.Returns a p i v) :
    (B.machine.run a p).pc i = .done v := by
  unfold Protocol.Returns at h
  generalize (B.machine.run a p).pc i = s at *
  cases s with
  | scan xs => cases xs <;> simp [Book.machine] at h
  | tell _ js => cases js <;> simp [Book.machine] at h
  | done => simp [Book.machine] at h; rw [h]
  | _ => simp [Book.machine] at h

theorem Locked.continue (h : Locked B v (B.machine.run a p)) (w : List (Fin n)) :
    Locked B v (B.machine.run a (p ++ w)) := by
  induction w using List.reverseRecOn with
  | nil => simpa
  | append_singleton w i ih =>
    rw [← List.append_assoc,Protocol.run,List.foldl_append (l := p ++ w)]
    exact ih.step ((event B a _ i).effect (accurate B a (p ++ w)))

theorem safe (B : Book n q l) : B.machine.Safe := by
  intro a p i v out
  obtain ⟨hv,valid⟩ := protected_return B a p (done_state out)
  refine ⟨valid,?_⟩
  intro w j d ret
  exact (hv.continue w).unique (protected_return B a _ (done_state ret)).1

end

end TruthMines.Results.SwapUpper
