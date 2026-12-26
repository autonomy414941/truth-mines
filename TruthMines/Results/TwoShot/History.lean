module

public import TruthMines.Results.TwoShot.Session

/-!
# The actual schedule witnesses a possible winning team
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

variable {A : Atlas P T} {dec : Decode P T} {out : P → Bool}

/-- This predicate uses only public data from the last snapshot, the
observer's identity and its own last response. -/
def Possible (x : Contest P T) (B : Board P T) (p : P) (z : Option T.Reply) (win : Bool) : Prop :=
  ∃ F S s r q v need, x.Hist r q v need win F S s ∧ visible B ⊆ F ∧ p ∈ S ∧ v p = z ∧
    (∀ i ∈ visible B, (B (i,.reply)).2 = .answer (r i)) ∧
    ∀ i ∈ S, (B (i,.plan)).2 = .action (q i) {j | need j i}

def announced (B : Board P T) : Set P := {p | (B (p,.plan)).2 ≠ .blank}

structure Accurate (B : Board P T) (r : Replies P T) (q : Queries P T)
    (need : P → P → Prop) : Prop where
  answer : ∀ i ∈ visible B, (B (i,.reply)).2 = .answer (r i)
  plan : ∀ i ∈ announced B, (B (i,.plan)).2 = .action (q i) {j | need j i}
  seen : ∀ i ∈ announced B, ∀ j, need j i → j ∈ visible B

namespace Session
variable (E : Session L A dec a b out)

theorem history (init : cell L 0 = A.x.start) {w : P} (hw : ∀ p, E.f w ≤ E.f p)
    {k : ℕ} (hk : k ≤ L.len) :
    A.x.Hist E.r E.q E.v E.need (A.x.team w) (earlier E.f k) (earlier E.s k) (cell L k) := by
  induction k with
  | zero =>
    simp only [init,earlier,Nat.not_lt_zero,Set.ofPred_false]
    exact .nil
  | succ k ih =>
    specialize ih (by omega)
    by_cases h : ∃ p, E.f p = k
    · obtain ⟨p,rfl⟩ := h
      rw [extend_earlier E.f_inj,advance (fun q => (E.distinct p q).symm),
        cell_call (E.trace p).one]
      refine .first ih p (by simp [earlier]) ?_ (E.trace p).reply
      intro he
      have hn : w ∉ earlier E.f (E.f p) := by simp [he]
      have hp : w = p := E.f_inj (le_antisymm (hw p) (le_of_not_gt hn))
      rw [hp]
    · have h' := not_exists.mp h
      rw [advance h']
      by_cases g : ∃ p, E.s p = k
      · obtain ⟨p,rfl⟩ := g
        rw [extend_earlier E.s_inj,cell_probe (E.trace p).two]
        refine .second ih p ?_ (by simp [earlier]) ?_ (E.trace p).result
        · change E.f p < E.s p
          have := E.timing p
          omega
        · intro j hj
          change E.f j < E.s p
          have := E.posted.req j p hj
          have := E.timing j
          have := E.timing p
          omega
      · rw [advance (not_exists.mp g),cell_same hk]
        · exact ih
        · intro p z hp
          exact (E.covered p k z hp).elim (fun e => h ⟨p,e.symm⟩) (fun e => g ⟨p,e.symm⟩)

theorem visible_iff {k : ℕ} (hk : k ≤ L.len) (p : P) :
    p ∈ visible (L.mem k).regs ↔ E.t p < k := by
  simp [visible,E.posted.first p k hk]

theorem announced_iff {k : ℕ} (hk : k ≤ L.len) (p : P) :
    p ∈ announced (L.mem k).regs ↔ E.u p < k := by
  simp [announced,E.posted.action p k hk]

theorem accurate {k : ℕ} (hk : k ≤ L.len) :
    Accurate (L.mem k).regs E.r E.q E.need := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [E.posted.first _ _ hk,ite_eq_left ⟨trivial,(E.visible_iff hk p).mp hp⟩]
  · intro p hp
    rw [E.posted.action _ _ hk,ite_eq_left ⟨trivial,(E.announced_iff hk p).mp hp⟩]
  · intro i hi j hj
    exact (E.visible_iff hk j).mpr ((E.posted.req j i hj).trans ((E.announced_iff hk i).mp hi))

theorem possible (init : cell L 0 = A.x.start) {w : P} (hw : ∀ p, E.f w ≤ E.f p) (p : P) :
    Possible A.x (L.mem (E.e p)).regs p (E.v p) (A.x.team w) := by
  have he : E.e p ≤ L.len := (E.trace p).times.2.2.2.2.2.2.le
  refine ⟨_,_,_,_,_,_,_,E.history init hw he,?_,(E.timing p).2.2.2.2.1,rfl,
    (E.accurate he).answer,?_⟩
  · intro i hi
    exact lt_trans (E.timing i).2.1 ((E.visible_iff he i).mp hi)
  · intro i hi
    exact (E.accurate he).plan i ((E.announced_iff he i).mpr (lt_trans (E.timing i).2.2.2.1 hi))

end Session

end Wire

end TruthMines.Results.TwoShot
