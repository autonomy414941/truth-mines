module

public import TruthMines.Results.TwoRegisters.Stability

/-!
# Two delayed posts cannot erase the next round

Suppose one process has finished the round, and the other two post to
different slots without either scanning in between. The left poster
will observe the right poster in its first scan. The right poster
will observe the left poster in its final scan. Of any two distinct
processes, one copies the other given these observations.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

theorem Name.exhaust : ∀ i j k : Name, i ≠ j → i ≠ k → j ≠ k →
    ∀ x : Name, x = i ∨ x = j ∨ x = k := by decide

theorem copies_pair {i j : Name} (ne : i ≠ j) (r : ℕ) :
    Copies r i j ∨ Copies r j i := by
  obtain ⟨_,_,_,all⟩ := roles r
  by_cases a : i = R r
  · exact .inl (.inr ⟨a,Ne.symm ne⟩)
  by_cases b : j = R r
  · exact .inr (.inr ⟨b,ne⟩)
  rcases all i with ei|ei|ei <;> rcases all j with ej|ej|ej
  all_goals first
    | exact .inl (.inl ⟨ei,ej⟩)
    | exact .inr (.inl ⟨ej,ei⟩)
    | exact (ne (ei.trans ej.symm)).elim
    | exact (a ei).elim
    | exact (b ej).elim

namespace Exec.Round

variable {D : Type} [Inhabited D] {E : Exec D} {r : ℕ} {i j k : Name}
  {F : E.Round r}

/-- The late delayed posts belong to the successful attempts. Their
two observations therefore expose each other. -/
theorem facing (A : F.Attempt i) (B : F.Attempt j) (st : E.Stable r)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (kl : F.time k < A.l) (kb : F.time k < B.b)
    (bl : B.scan < A.l) (ab : B.b < A.scan) (af : A.l < F.time j) : False := by
  have all := Name.exhaust i j k ij ik jk
  have notL : ∀ x v, A.l < v → v < F.time j → E.Post .left x v → E.rd x v = r → False := by
    intro x v hv _ hp he
    rcases all x with e|e|e <;> subst x
    · exact (A.lastL hp he).not_gt hv
    · exact (B.lastL hp he).not_gt (B.ls.trans (bl.trans hv))
    exact (F.before he.le).not_gt (kl.trans hv)
  have f : (E.mem (F.time j) .left).owner = i :=
    owner_after A.left af (((F.normal j).2.2 _).trans (F.number j)) notL
  have same : (E.mem A.scan .right).tag = r :=
    le_antisymm (F.no_late A.save A.numS _) (st (F.high k) (kl.trans A.ls).le _)
  have g : (E.mem A.scan .right).owner = j := by
    apply owner_after B.right ab same
    intro x v hv hv' hp he
    rcases all x with e|e|e <;> subst x
    · have h := A.finalB st (st (F.high k) (kb.trans hv).le) hp he
      have := A.sb
      omega
    · exact (B.lastB hp he).not_gt hv
    exact (F.before he.le).not_gt (kb.trans hv)
  rcases copies_pair ij r with cp|cp
  · have c := (F.no_copy i).2 (by rw [A.buf]; exact same)
    rw [A.buf,g] at c
    exact c cp
  have c := (F.no_copy j).1
  rw [f] at c
  exact c cp

/-- After k's normal exit no interval free of round-r scans can
contain round-r posts to both slots. -/
theorem no_block (F : E.Round r) (st : E.Stable r) {s t l b : ℕ}
    (ks : F.time k < s) (sl : s ≤ l) (lt : l < t) (sb : s ≤ b) (bt : b < t)
    (p : E.Post .left i l) (el : E.rd i l = r)
    (q : E.Post .right j b) (eb : E.rd j b = r)
    (h : ∀ x u, s ≤ u → u < t → E.Read x u → E.rd x u = r → False) : False := by
  obtain ⟨A⟩ := F.attempt i
  obtain ⟨B⟩ := F.attempt j
  have la := A.finalL st (st (F.high k) (by omega)) p el
  have bb := B.finalB st (st (F.high k) (by omega)) q eb
  subst l b
  have sa : t ≤ A.scan := le_of_not_gt (fun e =>
    h i _ (le_trans sl A.ls.le) e A.save A.numS)
  have bs : B.scan < s := lt_of_not_ge (fun e =>
    h j _ e (B.sb.trans bt) B.save B.numS)
  have bj : t ≤ F.time j := le_of_not_gt (fun e =>
    h j _ (le_trans sb B.bf.le) e ⟨(F.normal j).1,.inr (F.normal j).2.1⟩ (F.number j))
  have ij : i ≠ j := by
    intro e
    subst j
    have be := A.finalB st (st (F.high k) (ks.trans_le sb).le) q eb
    exact (A.sb.trans (be ▸ bt)).not_ge sa
  have ik : i ≠ k := fun e => (F.before el.le).not_gt (by have := congrArg F.time e; omega)
  have jk : j ≠ k := fun e => (F.before eb.le).not_gt (by have := congrArg F.time e; omega)
  exact facing A B st ij ik jk (by omega) (by omega) (by omega) (by omega) (by omega)

end Exec.Round

end TruthMines.Results.TwoRegisters
