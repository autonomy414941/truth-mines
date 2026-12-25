module

public import TruthMines.Results.TwoRegisters.Origin
public import TruthMines.Results.TwoRegisters.Progress

/-!
# Termination with one absent process

A process running forever must pass through each high round assigned
to it as P. Since it did not decide there, it saw that round's R.
The three names form a single cycle under this dependency.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

def predecessor : Name → Name
  | .red => .blue
  | .green => .red
  | .blue => .green

theorem rotation (i : Name) (s : ℕ) :
    ∃ r > s, P r = i ∧ R r = predecessor i := by
  cases i
  · exact ⟨3*s+3,by omega,by simp [P,R,predecessor,show (3*s+3)%3 = 0 by omega]⟩
  · exact ⟨3*s+1,by omega,by simp [P,R,predecessor,show (3*s+1)%3 = 1 by omega]⟩
  exact ⟨3*s+2,by omega,by simp [P,R,predecessor,show (3*s+2)%3 = 2 by omega]⟩

namespace Exec

variable {D : Type} [Inhabited D] {E : Exec D} {t r : ℕ} {i : Name}

theorem Runs.exit (h : E.Runs i) (hr : 0 < r) :
    ∃ t, E.Normal i t ∧ E.rd i t = r := by
  classical
  have ex := unbounded (r+1) i h
  have g : r+1 ≤ E.rd i (Nat.find ex) := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero =>
    rw [e,rd_zero] at g
    omega
  | succ t =>
    rw [e] at g
    have ub : ¬r+1 ≤ E.rd i t := Nat.find_min ex (show t < Nat.find ex by omega)
    have c := E.clock i t
    have up : E.rd i t < E.rd i (t+1) := by omega
    refine ⟨t,?_,by omega⟩
    by_cases hs : E.schedule t = some i
    · have v := visit hs
      have ne := h.2 (t+1)
      unfold rd at up
      unfold op at ne
      generalize E.loc i (t+1) = y at v up ne
      cases v with
      | normal a b => exact ⟨hs,a,b⟩
      | late _ _ _ => exact (ne rfl).elim
      | _ => exact (lt_irrefl _ up).elim
    unfold rd at up
    rw [still hs] at up
    exact (lt_irrefl _ up).elim

theorem Runs.sees (h : E.Runs (P r)) (hr : 0 < r) : ∃ t, E.rd (R r) t = r := by
  obtain ⟨t,hn,he⟩ := h.exit hr
  have mem (u : ℕ) (j : Slot) (eq : (E.mem u j).tag = r) (ho : (E.mem u j).owner = R r) :
      ∃ s, E.rd (R r) s = r := by
    obtain ⟨s,_,_,e,_⟩ := source (eq.symm ▸ hr : 0 < (E.mem u j).tag)
    rw [ho] at e
    exact ⟨s,e.trans eq⟩
  by_contra miss
  have hd : Decide (P r) (E.loc (P r) t) (E.mem t .left) := by
    unfold Decide
    unfold rd at he
    rw [he]
    refine ⟨rfl,fun ho => miss (mem t .left ((hn.2.2 _).trans he) ho),?_⟩
    intro ht ho
    obtain ⟨s,_,e⟩ := saved (E := E) (i := P r) (t := t) (ht.symm ▸ hr)
    change E.buf (P r) t = _ at e
    unfold buf at e
    rw [e] at ht ho
    exact miss (mem s .right ht ho)
  apply h.2 (t+1)
  unfold op
  rw [hn.next]
  simp [finish,Local.advance,hd]

theorem runs_of_large (h : ∀ s, ∃ t, s < E.rd i t) : E.Runs i := by
  have grow (s : ℕ) : ∃ u, s < u ∧ E.loc i u ≠ E.loc i s := by
    obtain ⟨u,hu⟩ := h (E.rd i s)
    exact ⟨u,lt_of_not_ge (fun e => hu.not_ge (E.mono i e)),
      fun e => hu.ne (congrArg Local.round e.symm)⟩
  constructor
  · intro s
    obtain ⟨u,hu,ne⟩ := grow s
    by_contra! no
    exact ne (no_steps hu.le fun t ht _ => no t ht)
  intro s hs
  obtain ⟨u,hu,ne⟩ := grow s
  exact ne (frozen hs hu.le)

theorem Runs.previous (h : E.Runs i) : E.Runs (predecessor i) := by
  apply runs_of_large
  intro s
  obtain ⟨r,hr,hp,ho⟩ := rotation i s
  obtain ⟨t,he⟩ := Runs.sees (E := E) (r := r) (hp.symm ▸ h) (by omega)
  rw [ho] at he
  exact ⟨t,hr.trans_eq he.symm⟩

theorem Runs.all (h : E.Runs i) (j : Name) : E.Runs j := by
  have h' := h.previous
  have h'' := h'.previous
  cases i <;> cases j <;> first | exact h | exact h' | exact h''

end Exec

theorem two_free (D : Type) [Inhabited D] : (algorithm D).TwoFree := by
  intro input σ ⟨i,t,ht⟩ j hj
  let E : Exec D := ⟨input,σ⟩
  by_contra miss
  have h : E.Runs j := by
    refine ⟨hj,fun u e => miss ⟨u,E.val j u,?_⟩⟩
    exact command_done.mpr ⟨e,rfl⟩
  obtain ⟨u,hu,hs⟩ := (h.all i).1 t
  exact ht _ hu hs

end TruthMines.Results.TwoRegisters
