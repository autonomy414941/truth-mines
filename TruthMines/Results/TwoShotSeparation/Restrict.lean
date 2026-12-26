module

public import TruthMines.Results.TwoShotSeparation.Objects

/-!
# Restricting a register protocol to a subset of its participants
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P Q : Type} {K : Kit} {j : Q → P}

/-- Reindex a local program. The post case is unreachable for ordinary programs. -/
def shrink (Q : Type) : Tree P K Bool → Tree Q K Bool
  | .done d => .done d
  | .ask .read f => .ask .read fun r => shrink Q (f r)
  | .ask (.write k v) f => .ask (.write k v) fun r => shrink Q (f r)
  | .ask (.post ..) _ => .done false
  | .ask (.use i z) f => .ask (.use i z) fun r => shrink Q (f r)

variable {t : Tree P K Bool} {n : ℕ}

theorem shrink_short (h : t.Short n) : (shrink Q t).Short n := by
  induction t generalizing n with
  | done => exact trivial
  | ask c f ih =>
    obtain ⟨k,hk,hf⟩ := h
    cases c with
    | post => exact trivial
    | _ => exact ⟨k,hk,fun r => ih r (hf r)⟩

theorem shrink_limit {i : K.Id} (h : t.Limit i n) : (shrink Q t).Limit i n := by
  induction t generalizing n with
  | done => exact trivial
  | ask c f ih =>
    obtain ⟨k,hk,hf⟩ := h
    cases c with
    | post => exact trivial
    | _ => exact ⟨k,hk,fun r => ih r (hf r)⟩

theorem shrink_end (h : Ordinary t) {v : Bool} (hd : shrink Q t = .done v) : t = .done v := by
  cases t with
  | done => exact congrArg Tree.done (Tree.done.inj hd)
  | ask c _ =>
    cases c with
    | post => exact False.elim h.1
    | _ => contradiction

def restrictConfig (j : Q → P) (c : Config P K Bool) : Config Q K Bool :=
  ⟨⟨c.mem.cells,c.mem.regs,fun _ => []⟩,fun i => shrink Q (c.pc (j i))⟩

variable {c : Config P K Bool}

theorem ordinary_move (h : ∀ p, Ordinary (c.pc p)) (i p : P) :
    Ordinary ((c.move i).pc p) := by
  by_cases e : p = i
  · subst p
    have hh := h i
    cases hc : c.pc i with
    | done => rw [Config.frozen hc]; exact hh
    | ask =>
      rw [hc] at hh
      rw [Config.moved hc]
      simp only [update_self]
      exact hh.2 _
  · rw [Config.other e]; exact h p

theorem shrink_update (hj : Injective j) (i : Q) (t : Tree P K Bool) :
    update (fun q => shrink Q (c.pc (j q))) i (shrink Q t) =
    fun q => shrink Q (update c.pc (j i) t (j q)) := by
  funext q
  by_cases e : q = i
  · subst q; simp
  · simp [e,hj.ne e]

theorem restrict_move (h : ∀ p, Ordinary (c.pc p)) (hj : Injective j) (i : Q) :
    (restrictConfig j c).move i = restrictConfig j (c.move (j i)) := by
  have hi := h (j i)
  cases e : c.pc (j i) with
  | done d =>
    have hd : (restrictConfig j c).pc i = .done d := by simp [restrictConfig,e,shrink]
    rw [Config.frozen hd,Config.frozen e]
  | ask a f =>
    rw [e] at hi
    rw [Config.moved e]
    cases a with
    | post => exact False.elim hi.1
    | _ =>
      simp only [restrictConfig,Config.move,e,shrink,Call.eval]
      rw [shrink_update hj]

theorem restrict_run (h : ∀ p, Ordinary (c.pc p)) (hj : Injective j) (l : List Q) :
    (restrictConfig j c).run l = restrictConfig j (c.run (l.map j)) := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,Config.run_cons,Config.run_cons,restrict_move h hj]
    exact ih (ordinary_move h _)

theorem ordinary_run (h : ∀ p, Ordinary (c.pc p)) (l : List P) :
    ∀ p, Ordinary ((c.run l).pc p) := by
  induction l generalizing c with
  | nil => exact h
  | cons i l ih => exact ih (ordinary_move h i)

def restriction (M : Protocol P K) (j : Q → P) : Protocol Q K :=
  ⟨⟨M.mem.cells,M.mem.regs,fun _ => []⟩,fun i v => shrink Q (M.code (j i) v)⟩

theorem restrict_solves [Nonempty Q] {M : Protocol P K}
    (h : M.Solves) (ho : ∀ i u, Ordinary (M.code i u)) (hj : Injective j) :
    (restriction M j).Solves := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty Q)
  let ext (u : Q → Bool) : P → Bool := Function.extend j u (fun _ => u i₀)
  have he (u : Q → Bool) (i : Q) : ext u (j i) = u i := hj.extend_apply _ _ _
  have init (u : Q → Bool) : (restriction M j).start u = restrictConfig j (M.start (ext u)) := by
    simp [restriction,Protocol.start,restrictConfig,he]
  have end' (u : Q → Bool) (l : List Q) (i : Q) (d : Bool)
      (hd : (((restriction M j).start u).run l).pc i = .done d) :
      ((M.start (ext u)).run (l.map j)).pc (j i) = .done d := by
    have hc (p : P) : Ordinary ((M.start (ext u)).pc p) := ho _ _
    rw [init,restrict_run hc hj] at hd
    exact shrink_end (Q := Q) (ordinary_run hc _ _) hd
  obtain ⟨n,hb⟩ := h.bounded
  refine ⟨⟨n,?_⟩,?_,?_,?_⟩
  · intro u i
    rw [init]
    exact shrink_short (hb (ext u) (j i))
  · intro u i a
    rw [init]
    exact shrink_limit (h.twice (ext u) (j i) a)
  · intro u l i k d e hd hk
    exact h.safe _ _ _ _ _ _ (end' u l i d hd) (end' u l k e hk)
  · rintro u d ⟨l,i,hd⟩
    obtain ⟨p,hp⟩ := h.valid (ext u) d ⟨_,_,end' u l i d hd⟩
    by_cases h : ∃ q, j q = p
    · obtain ⟨q,rfl⟩ := h
      exact ⟨q,(he u q).symm.trans hp⟩
    · exact ⟨i₀,by simpa [ext,Function.extend,h] using hp⟩

theorem CanSolve.subtest [Fintype Q] [Nontrivial Q] {C : Set Object}
    (h : CanSolve P C) (hj : Injective j) : ∃ T ∈ C, Pass Q T := by
  obtain ⟨K,hK,M,hs,ho⟩ := h
  obtain ⟨i,hi⟩ := (restrict_solves hs ho hj).necessary
  exact ⟨_,hK i,hi⟩

end TruthMines.Results.TwoShotSeparation
