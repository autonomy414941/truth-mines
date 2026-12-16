module

public import TruthMines.TwoShot.Valence

/-!
# A common object at the split
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {p q : P} {c d : Call P K} {m : Memory P K}

namespace Call

def target : Call P K → Option (P ⊕ K.Id)
  | .read | .write .. => none
  | .use i _ => some (.inr i)
  | .post i _ => some (.inl i)

def genuine (p : P) : Call P K → Prop
  | .post i _ => p ≠ i
  | _ => True

def Wipes (m : Memory P K) (p : P) (c : Call P K) (q : P) (d : Call P K) : Prop :=
  d.eval q (c.eval p m).1 = d.eval q m

def Comm (m : Memory P K) (p : P) (c : Call P K) (q : P) (d : Call P K) : Prop :=
  (d.eval q (c.eval p m).1).1 = (c.eval p (d.eval q m).1).1 ∧
  (d.eval q (c.eval p m).1).2 = (d.eval q m).2

theorem classify (m : Memory P K) (p : P) (c : Call P K) (q : P) (d : Call P K) :
    Wipes m p c q d ∨ Wipes m q d p c ∨ Comm m p c q d ∨
    (c.genuine p ∧ d.genuine q ∧ c.target = d.target ∧ c.target ≠ none) := by
  by_cases hp : c.genuine p
  case neg =>
    left
    cases c <;> simp [genuine] at hp
    simp [Wipes,eval,hp]
  by_cases hq : d.genuine q
  case neg =>
    right; left
    cases d <;> simp [genuine] at hq
    simp [Wipes,eval,hq]
  by_cases hu : c.target = d.target ∧ c.target ≠ none
  · exact .inr (.inr (.inr ⟨hp,hq,hu⟩))
  cases c <;> cases d <;> simp [target,genuine] at hp hq hu
  all_goals try first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  all_goals try
    solve
    | right; right; left; simp [Comm,eval,hp,hq]; rfl
    | right; right; left
      simp [Comm,eval,hp,hq,update_of_ne,hu,Ne.symm hu,update_comm hu]; rfl
  all_goals
    rename_i k a k' b
    by_cases h : k = k'
    · subst k'; left; simp [Wipes,eval]
    · right; right; left; simp [Comm,eval,update_comm h]; rfl

end Call

namespace Config

variable {b : Config P K Bool} {team : P → Bool} {n : ℕ}

theorem Split.same {f : c.Result → Tree P K Bool} {g : d.Result → Tree P K Bool}
    (h : b.Split team) (hb : b.Bound n) (ht : team p ≠ team q)
    (hp : b.pc p = .ask c f) (hq : b.pc q = .ask d g) :
    c.genuine p ∧ d.genuine q ∧ c.target = d.target ∧ c.target ≠ none := by
  have pq : p ≠ q := ne_of_apply_ne team ht
  have hp' := (other (x := b) pq).trans hp
  have hq' := (other (x := b) pq.symm).trans hq
  rcases Call.classify b.mem p c q d with w | w | ⟨w,z⟩ | h'
  · have hm : ((b.move p).move q).mem = (b.move q).mem := by
      rw [moved hq',moved hq,moved hp]; exact congrArg Prod.fst w
    have he : ((b.move p).move q).pc q = (b.move q).pc q := by
      rw [moved hq',moved hq,moved hp]
      simp only [update_self]; exact congrArg g (congrArg Prod.snd w)
    obtain ⟨d,u,v⟩ := common hm he ((hb.next p).next q q)
    exact (ht ((h.fixed p d u.of_next).symm.trans (h.fixed q d v))).elim
  · have hm : ((b.move q).move p).mem = (b.move p).mem := by
      rw [moved hp',moved hp,moved hq]; exact congrArg Prod.fst w
    have he : ((b.move q).move p).pc p = (b.move p).pc p := by
      rw [moved hp',moved hp,moved hq]
      simp only [update_self]; exact congrArg f (congrArg Prod.snd w)
    obtain ⟨d,u,v⟩ := common hm he ((hb.next q).next p p)
    exact (ht ((h.fixed p d v).symm.trans (h.fixed q d u.of_next))).elim
  · have hm : ((b.move p).move q).mem = ((b.move q).move p).mem := by
      rw [moved hq',moved hp',moved hq,moved hp]; exact w
    have he : ((b.move p).move q).pc q = ((b.move q).move p).pc q := by
      rw [other pq.symm,moved hq',moved hq,moved hp]
      simp only [update_self]; exact congrArg g z
    obtain ⟨d,u,v⟩ := common hm he ((hb.next p).next q q)
    exact (ht ((h.fixed p d u.of_next).symm.trans (h.fixed q d v.of_next))).elim
  · exact h'

theorem Split.location (h : b.Split team) (hb : b.Bound n) :
    ∃ i : K.Id, ∀ p : P, ∃ a f, b.pc p = .ask (.use i a) f := by
  choose c f hf using h.active
  obtain ⟨p,hp⟩ := h.onto false
  obtain ⟨q,hq⟩ := h.onto true
  have allp (j : P) : (c j).genuine j ∧ (c j).target = (c p).target ∧ (c j).target ≠ none := by
    by_cases hj : team j = team p
    · have h₁ := h.same hb (show team j ≠ team q by simp [hj,hp,hq]) (hf j) (hf q)
      have h₂ := h.same hb (show team q ≠ team p by simp [hp,hq]) (hf q) (hf p)
      exact ⟨h₁.1,h₁.2.2.1.trans h₂.2.2.1,h₁.2.2.2⟩
    · have h₁ := h.same hb hj (hf j) (hf p)
      exact ⟨h₁.1,h₁.2.2⟩
  cases e : (c p).target with
  | none => exact ((allp p).2.2 e).elim
  | some slot =>
    cases slot with
    | inl j =>
      have u := (allp j).1
      have v := (allp j).2.1.trans e
      generalize c j = w at u v
      cases w <;> simp [Call.target,Call.genuine] at u v
      exact (u v.symm).elim
    | inr i =>
      refine ⟨i,fun j => ?_⟩
      have h' : ∀ (c : Call P K) (f : c.Result → Tree P K Bool),
          c.target = some (.inr i) → b.pc j = .ask c f →
          ∃ a f, b.pc j = .ask (.use i a) f := by
        intro c f h₁ h₂
        cases c <;> simp [Call.target] at h₁
        subst i
        exact ⟨_,_,h₂⟩
      exact h' _ _ ((allp j).2.1.trans e) (hf j)

end Config

end TruthMines.TwoShot
