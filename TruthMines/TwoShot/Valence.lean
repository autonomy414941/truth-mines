module

public import TruthMines.TwoShot.Machine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Critical configurations for arbitrary decision trees
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {D : Type} {n k : ℕ} {a : K.Id} {t : Tree P K D}

theorem Tree.Short.mono (h : t.Short k) (hle : k ≤ n) : t.Short n := by
  cases t with
  | done => exact trivial
  | ask c f =>
    obtain ⟨i,hi,hf⟩ := h
    exact ⟨i, hi.trans_le hle,hf⟩

theorem Tree.Limit.mono (h : t.Limit a k) (hle : k ≤ n) : t.Limit a n := by
  cases t with
  | done => exact trivial
  | ask c f =>
    obtain ⟨i,hi,hf⟩ := h
    exact ⟨i, hi.trans hle,hf⟩

theorem Tree.Short.tail {c : Call P K} {f : c.Result → Tree P K D}
    (h : (Tree.ask c f).Short (n+1)) (r : c.Result) : (f r).Short n := by
  obtain ⟨l,hl,hf⟩ := h
  exact (hf r).mono (by omega)

theorem Tree.Limit.tail {c : Call P K} {f : c.Result → Tree P K D}
    (h : (Tree.ask c f).Limit a n) (r : c.Result) : (f r).Limit a n := by
  obtain ⟨l,hl,hf⟩ := h
  exact (hf r).mono (by omega)

namespace Config

variable {x : Config P K D} {p : P} {d e : D}

theorem Safe.next (h : x.Safe) (i : P) : (x.move i).Safe :=
  fun l => h (i :: l)

theorem Twice.next (h : x.Twice) (i : P) : (x.move i).Twice := by
  intro j a
  by_cases eq : j = i
  · subst j
    cases hx : x.pc i with
    | done => simp [frozen hx, hx,Tree.Limit]
    | ask =>
      have u := h i a
      rw [hx] at u
      rw [moved hx]
      simpa only [update_self] using u.tail _
  · rw [other eq]
    exact h _ _

theorem Bound.next (h : x.Bound n) (i : P) : (x.move i).Bound n := by
  intro j
  by_cases eq : j = i
  · subst j
    cases hx : x.pc i with
    | done => rw [frozen hx]; exact h _
    | ask =>
      have u := h i
      rw [hx] at u
      obtain ⟨l,hl,hf⟩ := u
      rw [moved hx]
      simp only [update_self]
      exact (hf _).mono hl.le
  · rw [other eq]
    exact h _

theorem solo (x : Config P K D) (p : P) (h : (x.pc p).Short n) :
    ∃ d, (x.run (List.replicate n p)).pc p = .done d := by
  induction n generalizing x with
  | zero =>
    cases e : x.pc p with
    | done d => exact ⟨d,e⟩
    | ask => simp [e,Tree.Short] at h
  | succ n ih =>
    rw [List.replicate_succ,run_cons]
    cases e : x.pc p with
    | done d => exact ⟨d,retain (keep e _) _⟩
    | ask =>
      apply ih
      rw [e] at h
      rw [moved e]
      simp only [update_self]
      exact h.tail _

theorem Possible.of_next (h : (x.move p).Possible d) : x.Possible d := by
  obtain ⟨l,i,hi⟩ := h
  exact ⟨p :: l,i,hi⟩

theorem Safe.unique (h : x.Safe) (hp : x.pc p = .done d) (he : x.Possible e) :
    d = e := by
  obtain ⟨l,i,hi⟩ := he
  exact h l p i d e (retain hp _) hi

variable {b : Config P K Bool}

def Both (x : Config P K Bool) : Prop := ∀ d, x.Possible d

/-- Which side of the partition takes the first step fixes the output. -/
structure Split (x : Config P K Bool) (team : P → Bool) : Prop where
  onto : Surjective team
  fixed : ∀ p d, (x.move p).Possible d → d = team p

theorem Both.awake (h : b.Both) (hs : b.Safe) (i : P) :
    ∃ c f, b.pc i = .ask c f := by
  cases he : b.pc i with
  | done d =>
    have h' := hs.unique he (h (!d))
    cases d <;> contradiction
  | ask c f => exact ⟨c,f,rfl⟩

theorem Both.first (h : b.Both) (hs : b.Safe) (d : Bool) :
    ∃ i, (b.move i).Possible d := by
  obtain ⟨l,p,hp⟩ := h d
  cases l with
  | nil =>
    obtain ⟨c,f,hf⟩ := h.awake hs p
    rw [run_nil, hf] at hp
    contradiction
  | cons i l => exact ⟨i,l,p,hp⟩

theorem Both.split (h : b.Both) (hs : b.Safe) (hb : b.Bound n)
    (last : ∀ i, ¬ (b.move i).Both) : ∃ team, b.Split team := by
  have someValue (i : P) : ∃ d, (b.move i).Possible d := by
    obtain ⟨d,e⟩ := solo _ i (hb.next i i)
    exact ⟨d,_,i,e⟩
  choose team ht using someValue
  have fixed (i : P) (d : Bool) (hd : (b.move i).Possible d) : d = team i := by
    by_contra hn
    apply last i
    intro w
    have e : w = d ∨ w = team i := by cases w <;> cases d <;> cases h : team i <;> simp_all
    rcases e with rfl | rfl
    · exact hd
    · exact ht i
  refine ⟨team,?_,fixed⟩
  intro d
  obtain ⟨i,hi⟩ := h.first hs d
  exact ⟨i,(fixed _ _ hi).symm⟩

theorem Both.critical [Fintype P] (h : b.Both) (hs : b.Safe) (hb : b.Bound n)
    (hq : b.Twice) : ∃ y : Config P K Bool, y.Bound n ∧ y.Twice ∧ ∃ t, y.Split t := by
  suffices ∀ (k : ℕ) (x : Config P K Bool) (r : P → ℕ), (∑ p, r p) = k →
      x.Both → x.Safe → x.Bound n → x.Twice → (∀ p, (x.pc p).Short (r p)) →
      ∃ y : Config P K Bool, y.Bound n ∧ y.Twice ∧ ∃ t, y.Split t from
    this _ b (fun _ => n) rfl h hs hb hq hb
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x r hr hx hs hb hq ht
    by_cases last : ∀ i, ¬ (x.move i).Both
    · exact ⟨x,hb,hq,hx.split hs hb last⟩
    push Not at last
    obtain ⟨i,hi⟩ := last
    obtain ⟨c,f,hf⟩ := hx.awake hs i
    have u := ht i
    rw [hf] at u
    obtain ⟨v,hv,htail⟩ := u
    let r' := update r i v
    have dec : ∑ p, r' p < k := by
      rw [← hr, ← Finset.sum_erase_add _ r (Finset.mem_univ i),
        ← Finset.sum_erase_add _ r' (Finset.mem_univ i)]
      have he : ∑ p ∈ Finset.univ.erase i, r' p = ∑ p ∈ Finset.univ.erase i, r p :=
        Finset.sum_congr rfl fun p hp => update_of_ne (Finset.mem_erase.mp hp).1 _ _
      rw [he]
      simpa [r'] using hv
    apply ih _ dec _ r' rfl hi (hs.next _) (hb.next _) (hq.next _)
    intro j
    by_cases e : j = i
    · subst j; rw [moved hf]; simp only [r',update_self]; exact htail _
    · rw [other e, show r' j = r j from update_of_ne e _ _]
      exact ht j

end Config

namespace Config
variable {b : Config P K Bool} {team : P → Bool}

theorem Split.opponent (h : b.Split team) (p : P) : ∃ q, team p ≠ team q := by
  obtain ⟨q,hq⟩ := h.onto (!team p)
  exact ⟨q, by simp only [hq]; cases team p <;> decide⟩

theorem Split.active (h : b.Split team) (p : P) : ∃ c f, b.pc p = .ask c f := by
  cases e : b.pc p with
  | ask c f => exact ⟨c,f,rfl⟩
  | done d =>
    have t (i : P) := h.fixed i d ⟨[],p,keep e i⟩
    obtain ⟨q,hq⟩ := h.opponent p
    exact (hq ((t p).symm.trans (t q))).elim

/-- Continuations with the same memory and same local state of a single
process have a common possible outcome, by a solo execution. -/
theorem common {D : Type} {x y : Config P K D} {p : P}
    (hm : x.mem = y.mem) (he : x.pc p = y.pc p) (h : (x.pc p).Short n) :
    ∃ d, x.Possible d ∧ y.Possible d := by
  induction n generalizing x y with
  | zero =>
    cases e : x.pc p with
    | done d => exact ⟨d,⟨[],p,e⟩,[],p,he.symm.trans e⟩
    | ask => simp [e,Tree.Short] at h
  | succ n ih =>
    cases e : x.pc p with
    | done d => exact ⟨d,⟨[],p,e⟩,[],p,he.symm.trans e⟩
    | ask c f =>
      have ey := he.symm.trans e
      rw [e] at h
      have m : (x.move p).mem = (y.move p).mem := by rw [moved e,moved ey]; simp [hm]
      have s : (x.move p).pc p = (y.move p).pc p := by rw [moved e,moved ey]; simp [hm]
      obtain ⟨d,dx,dy⟩ := ih m s (by rw [moved e]; simp only [update_self]; exact h.tail _)
      exact ⟨d, dx.of_next, dy.of_next⟩

end Config

end TruthMines.TwoShot
