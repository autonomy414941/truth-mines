module

public import TruthMines.Results.TwoRegisters.Round

/-!
# The four instructions of the final attempt

An ordinary exit has a preceding left post, a scan saving the right
entry, and a right post. No other step of this process intervenes.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Exec

variable {D : Type} [Inhabited D] {E : Exec D} {t u r : ℕ} {i : Name}

def Gap (E : Exec D) (i : Name) (s t : ℕ) : Prop :=
  ∀ v, s < v → v < t → E.schedule v ≠ some i

theorem previous (h : E.op i t ≠ .putL) :
    ∃ u, u < t ∧ E.schedule u = some i ∧ E.Gap i u t ∧
      Visit i (E.loc i u) (E.mem u) (E.loc i t) := by
  classical
  have ex : ∃ u, u < t ∧ E.schedule u = some i := by
    by_contra hn
    have e := no_steps (E := E) (i := i) t.zero_le fun v _ hv g => hn ⟨v,hv,g⟩
    exact h (congrArg Local.stage e)
  obtain ⟨u,hu,hs,hg⟩ := last_before ex
  exact ⟨u,hu,hs,hg,no_steps hu hg ▸ visit hs⟩

theorem previous_right (h : E.op i t = .readL) :
    ∃ u, u < t ∧ E.Post .right i u ∧ E.Gap i u t ∧
      E.rd i u = E.rd i t ∧ E.buf i u = E.buf i t := by
  obtain ⟨u,hu,hs,hg,v⟩ := previous (show E.op i t ≠ .putL by simp [h])
  refine ⟨u,hu,⟨hs,?_⟩,hg,?_⟩
  all_goals
    unfold op at h
    simp only [rd,buf,op] at *
    generalize E.loc i t = z at h v ⊢
    cases v <;> simp_all [put,Local.atStage,finish,Local.advance]
    split at h <;> contradiction

theorem previous_save (h : E.op i t = .putR) :
    ∃ u, u < t ∧ E.schedule u = some i ∧ E.op i u = .readR ∧ E.Gap i u t ∧
      E.rd i u = E.rd i t ∧ E.buf i t = E.mem u .right := by
  obtain ⟨u,hu,hs,hg,v⟩ := previous (show E.op i t ≠ .putL by simp [h])
  refine ⟨u,hu,hs,?_,hg,?_⟩
  all_goals
    unfold op at h
    simp only [rd,buf,op] at *
    generalize E.loc i t = z at h v ⊢
    cases v <;> simp_all [Local.atStage,finish,Local.advance]
    split at h <;> contradiction

theorem previous_left (h : E.op i t = .readR) :
    ∃ u, u < t ∧ E.Post .left i u ∧ E.Gap i u t ∧ E.rd i u = E.rd i t := by
  obtain ⟨u,hu,hs,hg,v⟩ := previous (show E.op i t ≠ .putL by simp [h])
  refine ⟨u,hu,⟨hs,?_⟩,hg,?_⟩
  all_goals
    unfold op at h
    simp only [rd,op] at *
    generalize E.loc i t = z at h v ⊢
    cases v <;> simp_all [put,Local.atStage,finish,Local.advance]
    split at h <;> contradiction

namespace Round

structure Attempt (F : E.Round r) (i : Name) where
  l : ℕ
  scan : ℕ
  b : ℕ
  ls : l < scan
  sb : scan < b
  bf : b < F.time i
  left : E.Post .left i l
  save : E.Read i scan
  right : E.Post .right i b
  quietL : E.Gap i l scan
  quietS : E.Gap i scan b
  quietB : E.Gap i b (F.time i)
  numL : E.rd i l = r
  numS : E.rd i scan = r
  numB : E.rd i b = r
  buf : E.buf i (F.time i) = E.mem scan .right

variable (F : E.Round r)

theorem attempt (i : Name) : Nonempty (F.Attempt i) := by
  obtain ⟨b,hb,hp,hg,he,hu⟩ := previous_right (F.normal i).2.1
  obtain ⟨s,hs,hx,hk,hw,hn,hs'⟩ := previous_save hp.2
  obtain ⟨l,hl,hq,hv,hr⟩ := previous_left hk
  have e := he.trans (F.number i)
  exact ⟨⟨l,s,b,hl,hs,hb,hq,⟨hx,.inl hk⟩,hp,hv,hw,hg,hr.trans (hn.trans e),
    hn.trans e,e,hu.symm.trans hs'⟩⟩

variable {F} (A : F.Attempt i)

theorem Attempt.lt : A.l < F.time i := A.ls.trans (A.sb.trans A.bf)

theorem Attempt.lastL (hp : E.Post .left i t) (hn : E.rd i t = r) : t ≤ A.l := by
  have hf := F.earlier hn (show E.op i t ≠ .readL by rw [hp.2]; decide)
  by_contra! h
  rcases lt_trichotomy t A.scan with e|e|e
  · exact A.quietL _ h e hp.1
  · have g := A.save.2
    rw [← e,hp.2] at g
    simp [put,Stage.Read] at g
  rcases lt_trichotomy t A.b with b|b|b
  · exact A.quietS _ e b hp.1
  · have g := A.right.2
    rw [← b,hp.2] at g
    contradiction
  exact A.quietB _ b hf hp.1

theorem Attempt.lastB (hp : E.Post .right i t) (hn : E.rd i t = r) : t ≤ A.b := by
  have hf := F.earlier hn (show E.op i t ≠ .readL by rw [hp.2]; decide)
  by_contra! h
  exact A.quietB _ h hf hp.1

end Round

end TruthMines.Results.TwoRegisters.Exec
