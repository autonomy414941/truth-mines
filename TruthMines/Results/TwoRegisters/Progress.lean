module

public import TruthMines.Results.TwoRegisters.Clock

/-!
# Round numbers of processes that keep running

In any execution, even one with all three processes running, an
undecided process taking infinitely many steps must reach arbitrarily
high rounds. Induct on a common lower bound for all sufficiently late
posts. Once a process posts to both registers at this bound, neither
register can fall below it again.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

def Stage.cycle : Stage → Stage
  | .putL => .readR
  | .readR => .putR
  | .putR => .readL
  | .readL => .putL
  | .stopped => .stopped

namespace Exec

variable {D : Type} [Inhabited D] {E : Exec D} {t u r : ℕ} {i k : Name} {j : Slot}

def Runs (E : Exec D) (i : Name) : Prop :=
  Often (fun t => E.schedule t = some i) ∧ ∀ t, E.op i t ≠ .stopped

theorem Runs.next (h : E.Runs i) (t : ℕ) :
    ∃ u, t ≤ u ∧ E.schedule u = some i ∧ E.loc i u = E.loc i t := by
  classical
  have g : ∃ u, t ≤ u ∧ E.schedule u = some i := h.1 t
  obtain ⟨le,hs⟩ := Nat.find_spec g
  exact ⟨_,le,hs,no_steps le fun v hv hv' e => Nat.find_min g hv' ⟨hv,e⟩⟩

theorem cycle (hs : E.schedule t = some i) (eq : E.rd i (t+1) = E.rd i t) :
    E.op i (t+1) = (E.op i t).cycle := by
  have v := visit hs
  unfold op rd at *
  generalize E.loc i (t+1) = y at v eq ⊢
  cases v <;> simp_all [Local.atStage,finish,Local.advance,Stage.cycle]

theorem Runs.stages (h : E.Runs i) (eq : ∀ u ≥ t, E.rd i u = r)
    (s : Stage) (ne : s ≠ .stopped) :
    ∃ u ≥ t, E.schedule u = some i ∧ E.op i u = s := by
  let atS (k : Stage) := ∃ u ≥ t, E.schedule u = some i ∧ E.op i u = k
  have next (k : Stage) (hk : atS k) : atS k.cycle := by
    obtain ⟨u,hu,hs,he⟩ := hk
    obtain ⟨v,hv,ha,hb⟩ := h.next (u+1)
    refine ⟨v,by omega,ha,?_⟩
    exact (congrArg Local.stage hb).trans ((cycle hs
      ((eq _ (by omega : u+1 ≥ t)).trans (eq u hu).symm)).trans (congrArg Stage.cycle he))
  obtain ⟨u,hu,hs⟩ := h.1 t
  have a : atS (E.op i u) := ⟨u,hu,hs,rfl⟩
  have b := next _ a
  have c := next _ b
  have d := next _ c
  have m := h.2 u
  change atS s
  cases e : E.op i u <;> rw [e] at a b c d m <;> cases s <;>
    first | exact a | exact b | exact c | exact d | contradiction

def Late (E : Exec D) (r t : ℕ) :=
  ∀ u ≥ t, ∀ j k, E.Post j k u → r ≤ E.rd k u

theorem late {r : ℕ} (h : ∀ i, E.Runs i → ∃ t, r ≤ E.rd i t) :
    ∃ t, E.Late r t := by
  have one (i : Name) : ∃ t, ∀ u ≥ t, ∀ j, E.Post j i u → r ≤ E.rd i u := by
    by_cases occ : Often (fun u => E.schedule u = some i)
    · by_cases live : ∀ t, E.op i t ≠ .stopped
      · obtain ⟨t,ht⟩ := h i ⟨occ,live⟩
        exact ⟨t,fun _ e _ _ => ht.trans (E.mono i e)⟩
      push Not at live
      obtain ⟨t,ht⟩ := live
      refine ⟨t,?_⟩
      intro u hu j hp
      have g := (stopped ht hu).symm.trans hp.2
      cases j <;> contradiction
    obtain ⟨t,ht⟩ := Often.later occ
    exact ⟨t,fun u hu _ hp => (ht u hu hp.1).elim⟩
  obtain ⟨t,ht⟩ := combine one
  exact ⟨t,fun u hu j i hp => ht i u hu j hp⟩

theorem Late.after (h : E.Late r t) (hu : t ≤ u) (hp : E.Post j i u) :
    ∀ v, u < v → r ≤ (E.mem v j).tag := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    change r ≤ (E.mem (u+1) j).tag
    rw [hp.after]
    exact h u hu j i hp
  | succ v hv ih =>
    rcases E.mem_step j v with ⟨e,_⟩|⟨k,hk,e⟩ <;> rw [e]
    · exact ih
    exact h v (by omega) j k hk

theorem Runs.progress (h : E.Runs i) (base : E.Late r t)
    (eq : ∀ u ≥ t, E.rd i u = r) : False := by
  obtain ⟨a,ha,sa,ka⟩ := h.stages eq .putL (by decide)
  obtain ⟨b,hb,sb,kb⟩ := h.stages eq .putR (by decide)
  let v := a+b+1
  have hv : t ≤ v := by omega
  obtain ⟨u,hu,hs,hk⟩ := h.stages (t := v) (r := r)
    (fun w e => eq w (hv.trans e)) .readL (by decide)
  have he := eq u (hv.trans hu)
  have rd : E.Read i u := ⟨hs,.inr hk⟩
  have hn : E.Normal i u := by
    refine ⟨hs,hk,fun j => le_antisymm (rd.bound (h.2 _) j) ?_⟩
    rw [he]
    cases j
    · exact base.after ha (show E.Post .left i a from ⟨sa,ka⟩) u (by omega)
    exact base.after hb (show E.Post .right i b from ⟨sb,kb⟩) u (by omega)
  have := eq (u+1) (by omega)
  have := hn.inc
  omega

theorem unbounded (r : ℕ) (i : Name) (h : E.Runs i) : ∃ t, r ≤ E.rd i t := by
  induction r generalizing i with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨t,ht⟩ := late ih
    obtain ⟨u,hu⟩ := ih i h
    by_contra! hle
    apply h.progress (t := t+u) (r := r)
    · exact fun v hv => ht v (by omega)
    intro v hv
    have := hu.trans (E.mono i (show u ≤ v by omega))
    exact le_antisymm (Nat.le_of_lt_succ (hle v)) this

end Exec

end TruthMines.Results.TwoRegisters
