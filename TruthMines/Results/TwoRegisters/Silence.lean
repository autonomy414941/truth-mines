module

public import TruthMines.Results.TwoRegisters.Overlap

/-!
# Two processes cannot both miss the others

If the final left entry of process i is its own, its left post remained
intact through its right post. Both registers had reached this round
by then. A second such process starting later would have to see a
different process on the right. Thus P cannot decide in a round with
three distinct estimates.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Exec.Round

variable {D : Type} [Inhabited D] {E : Exec D} {r : ℕ} {i j : Name}

def Silent (F : E.Round r) (i : Name) : Prop :=
  (E.mem (F.time i) .left).owner = i ∧
  ((E.buf i (F.time i)).tag = r → (E.buf i (F.time i)).owner = i)

variable {F : E.Round r}

theorem Silent.intact (h : F.Silent i) (A : F.Attempt i) :
    ∀ t, A.l < t → t < F.time i → ¬∃ k, E.Post .left k t := by
  have e := ((F.normal i).2.2 .left).trans (F.number i)
  obtain ⟨k,u,_,hp,hm,hl⟩ := writer (e.symm ▸ F.positive :
    0 < (E.mem (F.time i) .left).tag)
  have he : k = i := (congrArg Message.owner hm).symm.trans h.1
  subst k
  rw [hm] at e
  have le := A.lastL hp e
  exact fun t ht => hl t (le.trans_lt ht)

theorem Silent.high (h : F.Silent i) (A : F.Attempt i) : E.High r (A.b+1) := by
  intro j
  cases j with
  | left =>
    have e : E.mem (F.time i) .left = E.mem (A.b+1) .left :=
      mem_same A.bf fun t ht => h.intact A t ((A.ls.trans A.sb).trans ht)
    rw [← e]
    exact F.high i _
  | right =>
    rw [A.right.after]
    exact A.numB.ge

theorem Silent.ordered (h : F.Silent i) (g : F.Silent j) (ne : i ≠ j)
    (st : E.Stable r) (A : F.Attempt i) (B : F.Attempt j) (lt : A.l < B.l) : False := by
  have le : F.time i ≤ B.l :=
    le_of_not_gt (fun hl => h.intact A _ lt hl ⟨j,B.left⟩)
  have b := A.bf.trans_le (le.trans B.ls.le)
  have eq : (E.mem B.scan .right).tag = r :=
    le_antisymm (F.no_late B.save B.numS _) (st (h.high A) b _)
  have owner : (E.mem B.scan .right).owner = j := by
    rw [← B.buf]
    exact g.2 (by rw [B.buf]; exact eq)
  obtain ⟨k,u,hu,hp,hm,hl⟩ := writer (eq.symm ▸ F.positive :
    0 < (E.mem B.scan .right).tag)
  have he : k = j := (congrArg Message.owner hm).symm.trans owner
  subst k
  rw [hm] at eq
  rcases lt_trichotomy u A.b with lo|same|hi
  · exact hl _ lo b ⟨i,A.right⟩
  · subst u
    exact ne (Option.some.inj (A.right.1.symm.trans hp.1))
  have eb := B.finalB st (st (h.high A) hi) hp eq
  exact (eb ▸ hu : B.b < B.scan).not_ge B.sb.le

theorem Silent.unique (h : F.Silent i) (g : F.Silent j) (st : E.Stable r) : i = j := by
  obtain ⟨A⟩ := F.attempt i
  obtain ⟨B⟩ := F.attempt j
  by_contra hn
  rcases lt_trichotomy A.l B.l with lt|eq|lt
  · exact h.ordered g hn st A B lt
  · have hs := A.left.1
    rw [eq] at hs
    exact hn (Option.some.inj (hs.symm.trans B.left.1))
  exact g.ordered h (Ne.symm hn) st B A lt

theorem silent_R (F : E.Round r) : F.Silent (R r) := by
  have h := F.no_copy (R r)
  constructor
  · by_contra hn
    exact h.1 (.inr ⟨rfl,hn⟩)
  intro e
  by_contra hn
  exact h.2 e (.inr ⟨rfl,hn⟩)

theorem no_decision (F : E.Round r) (st : E.Stable r) (i : Name) :
    E.op i (F.time i + 1) ≠ .stopped := by
  unfold op
  rw [(F.normal i).next]
  simp only [finish,Local.advance]
  split
  · rename_i h
    unfold Decide at h
    have e := F.number i
    unfold rd at e
    rw [e] at h
    obtain ⟨hi,hl,hb⟩ := h
    have silence : F.Silent i := by
      have show_self (j : Name) (ne : j ≠ R r) (cp : ¬Copies r i j) : j = i := by
        rcases (roles r).2.2.2 j with hp|hq|hr
        · exact hp.trans hi.symm
        · exact (cp (.inl ⟨hi,hq⟩)).elim
        exact (ne hr).elim
      exact ⟨show_self _ hl (F.no_copy i).1,fun ht =>
        show_self _ (hb ht) ((F.no_copy i).2 ht)⟩
    exact ((roles r).2.1 (hi.symm.trans (silence.unique F.silent_R st))).elim
  exact fun h => nomatch h

end TruthMines.Results.TwoRegisters.Exec.Round
