module

public import TruthMines.Results.TwoShotSeparation.Effects

/-!
# The two callers of a slot receive the earlier vote
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c : P} {l : List P} {a b : P → ℕ} {v out : P → Bool}

namespace Layer
variable (E : Layer L c l a b v out) {p q i : P} {k : ℕ}

theorem match_time (hi : i ∈ l) (hp : p = c ∨ p = i) :
    E.f p < E.u p i ∧ E.u p i < E.s p ∧ L.At p (E.u p i) (vote c i (team c p)) := by
  have hm : p ∈ c :: l := by simp only [List.mem_cons]; grind
  exact (E.tr p hm).games.played i hi hp

theorem slot_winner (st : Start L) (hi : i ∈ l)
    (hp : p = c ∨ p = i) (hq : q = c ∨ q = i) (hne : p ≠ q)
    (hlt : E.u p i < E.u q i) :
    answer L c i p (E.u p i) = team c p ∧ answer L c i q (E.u q i) = team c p := by
  have order (k : ℕ) (r : P) (z : Bool) (h : L.At r k (vote c i z)) :
      k = E.u p i ∨ k = E.u q i := by
    obtain ⟨_,_,hr,he,_⟩ := E.voted h
    grind
  have ha := (E.match_time hi hp).2.2
  have hb := (E.match_time hi hq).2.2
  have h₁ : slot L c i (E.u p i) = .free := by
    refine (slot_gap (Nat.zero_le _) ha.1.le ?_).trans (st.2 c i)
    intro k _ h r z he
    have := order _ _ _ he
    omega
  have h₂ : slot L c i (E.u q i) = .held (team c p) := by
    have h := slot_gap (c := c) (i := i) hlt hb.1.le (by
      intro k h k' r z he
      have := order _ _ _ he
      omega)
    rw [h,vote_step ha,h₁]
    rfl
  simp [answer,h₁,h₂,pairStep]

theorem duel (st : Start L) (hc : c ∉ l) (hi : i ∈ l) :
    (answer L c i c (E.u c i) = true ∧ answer L c i i (E.u i i) = true ∧ E.f c < E.s i) ∨
    (answer L c i c (E.u c i) = false ∧ answer L c i i (E.u i i) = false ∧ E.f i < E.s c) := by
  have ne : i ≠ c := by rintro rfl; contradiction
  have hc' : c = c ∨ c = i := .inl rfl
  have hi' : i = c ∨ i = i := .inr rfl
  obtain ⟨fc,sc,vc⟩ := E.match_time hi hc'
  obtain ⟨fi,si,vi⟩ := E.match_time hi hi'
  rcases lt_trichotomy (E.u c i) (E.u i i) with h | h | h
  · obtain ⟨ac,ai⟩ := E.slot_winner st hi hc' hi' ne.symm h
    left; simp [ac,ai,team]; omega
  · rw [h] at vc
    exact (ne (vi.unique vc).1).elim
  · obtain ⟨ai,ac⟩ := E.slot_winner st hi hi' hc' ne h
    right; simp [ac,ai,team,ne]; omega

theorem challenger (hi : i ∈ l) (hc : c ∉ l) : E.side i = answer L c i i (E.u i i) := by
  have ne : i ≠ c := by rintro rfl; contradiction
  apply Bool.eq_iff_iff.mpr
  rw [(E.tr i (List.mem_cons_of_mem _ hi)).games.result]
  constructor
  · exact fun h => h i hi (.inr rfl)
  · rintro h j _ (h' | h')
    · contradiction
    · subst j; exact h

theorem captain (st : Start L) (hc : c ∉ l) :
    (E.side c = true ↔ ∀ i ∈ l, E.side i = true) ∧
    (E.side c = false → ∃ i ∈ l, E.side i = false ∧ E.f i < E.s c) := by
  have act := (E.tr c List.mem_cons_self).games.result
  have same (i : P) (hi : i ∈ l) : answer L c i c (E.u c i) = E.side i := by
    rw [E.challenger hi hc]
    rcases E.duel st hc hi with ⟨a,b,_⟩ | ⟨a,b,_⟩ <;> exact a.trans b.symm
  have all : E.side c = true ↔ ∀ i ∈ l, E.side i = true := by
    rw [act]
    exact ⟨fun h i hi => (same i hi).symm.trans (h i hi (.inl rfl)),
      fun h i hi _ => (same i hi).trans (h i hi)⟩
  refine ⟨all,?_⟩
  intro hn
  have no : ¬∀ i ∈ l, E.side i = true := by simp [← all,hn]
  push Not at no
  obtain ⟨i,hi,he⟩ := no
  refine ⟨i,hi,by simpa using he,?_⟩
  rcases E.duel st hc hi with ⟨a,_,_⟩ | ⟨_,_,h⟩
  · have := (same i hi).symm.trans a
    simp_all
  · exact h

end Layer

end Bank

end TruthMines.Results.TwoShotSeparation
