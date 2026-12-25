module

public import TruthMines.Results.TwoRegisters.Clock

/-!
# Where the estimates come from

Cut an execution at a round number r. Every estimate above this cut
descends from an ordinary completion of round r. This also accounts for
early returns on seeing a later round, since those copy an estimate
already above the cut. For r = 0 the sources are the private inputs.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Exec

variable {D : Type} [Inhabited D] {E : Exec D} {i : Name} {r t u : ℕ}

theorem changed (h : E.rd i t < E.rd i (t+1)) :
    E.Normal i t ∨
    ∃ j, E.rd i t < (E.mem t j).tag ∧ E.val i (t+1) = (E.mem t j).val := by
  by_cases hs : E.schedule t = some i
  · have g := visit hs
    unfold rd val at *
    generalize E.loc i (t+1) = y at g h ⊢
    cases g with
    | normal h' e => exact .inl ⟨hs,h',e⟩
    | late _ j gt => exact .inr ⟨j,gt,rfl⟩
    | _ => exact (lt_irrefl _ h).elim
  unfold rd at h
  rw [still hs] at h
  exact (lt_irrefl _ h).elim

theorem Normal.value (h : E.Normal i t) :
    E.val i (t+1) = choice i (E.loc i t) (E.mem t .left) := by
  unfold val
  rw [h.next]
  rfl

theorem Normal.copied (h : E.Normal i t) :
    E.val i (t+1) = E.val i t ∨
    ∃ j u, u ≤ t ∧ (E.mem u j).tag = E.rd i t ∧ E.val i (t+1) = (E.mem u j).val := by
  rw [h.value]
  unfold choice
  split
  · exact .inr ⟨.left,t,le_rfl,h.2.2 _,rfl⟩
  split
  · rename_i e
    have eq : (E.buf i t).tag = E.rd i t := e.1
    obtain ⟨u,hu,he⟩ := saved (eq.symm ▸ E.pos i t : 0 < (E.buf i t).tag)
    exact .inr ⟨.right,u,hu.le,he ▸ eq,congrArg Message.val he⟩
  exact .inl rfl

theorem carries (E : Exec D) (r T : ℕ) (H : D → Prop)
    (ini : r = 0 → ∀ i u, u < T → E.schedule u = some i → H (E.input i))
    (end_ : ∀ i t, E.Normal i t → E.rd i t = r → H (E.val i (t+1)))
    (i : Name) (t : ℕ) (ht : t ≤ T) (hi : ∃ u < T, E.schedule u = some i)
    (gt : r < E.rd i t) : H (E.val i t) := by
  induction t using Nat.strong_induction_on generalizing i with
  | h t ih =>
    cases t with
    | zero =>
      obtain ⟨u,hu,hs⟩ := hi
      rw [rd_zero] at gt
      exact ini (by omega) i u hu hs
    | succ t =>
      have old (j : Slot) (u : ℕ) (hu : u ≤ t) (e : r < (E.mem u j).tag) :
          H (E.mem u j).val := by
        obtain ⟨v,hv,hp,he,hf⟩ := source (lt_of_le_of_lt (Nat.zero_le _) e)
        rw [← hf]
        exact ih v (by omega) _ (by omega) ⟨v,by omega,hp.1⟩ (he.symm ▸ e)
      rcases E.clock i t with a|a
      · rw [a.2]
        exact ih t (by omega) i (by omega) hi (a.1 ▸ gt)
      rcases changed (show E.rd i t < E.rd i (t+1) by omega) with hn|⟨j,e,hv⟩
      · by_cases eq : E.rd i t = r
        · exact end_ i t hn eq
        have g : r < E.rd i t := by omega
        rcases hn.copied with hv|⟨j,u,hu,he,hv⟩
        · rw [hv]
          exact ih t (by omega) i (by omega) hi g
        rw [hv]
        exact old _ _ hu (he.symm ▸ g)
      rw [hv]
      exact old _ _ le_rfl (by omega)

theorem scheduled (h : E.op i t = .stopped) : ∃ u < t, E.schedule u = some i := by
  by_contra hn
  have e := no_steps (E := E) (i := i) t.zero_le fun v _ hv g => hn ⟨v,hv,g⟩
  unfold op at h
  rw [e] at h
  contradiction

theorem valid (h : E.op i t = .stopped) :
    ∃ j u, u < t ∧ E.schedule u = some j ∧ E.input j = E.val i t :=
  E.carries 0 t (fun d => ∃ j u, u < t ∧ E.schedule u = some j ∧ E.input j = d)
    (fun _ j u hu hs => ⟨j,u,hu,hs,rfl⟩)
    (fun j u _ e => ((E.pos j u).ne' e).elim) i t le_rfl (scheduled h) (E.pos i t)

theorem origin (h : E.op i t = .stopped) (hr : 0 < r) (gt : r < E.rd i t) :
    ∃ j u, E.Normal j u ∧ E.rd j u = r ∧ E.val j (u+1) = E.val i t :=
  E.carries r t (fun d => ∃ j u, E.Normal j u ∧ E.rd j u = r ∧ E.val j (u+1) = d)
    (fun e => (hr.ne' e).elim) (fun j u hn e => ⟨j,u,hn,e,rfl⟩)
    i t le_rfl (scheduled h) gt

end TruthMines.Results.TwoRegisters.Exec
