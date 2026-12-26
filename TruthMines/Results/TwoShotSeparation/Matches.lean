module

public import TruthMines.Results.TwoShotSeparation.Budget

/-!
# Each match has exactly two participants and each participates once
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c p i j : P} {l : List P} {a b k : ℕ} {d : Bool}

structure Matches (L : Log P) (c p : P) (l : List P) (a b : ℕ) (d : Bool)
    (u : P → ℕ) : Prop where
  played : ∀ i ∈ l, p = c ∨ p = i →
    a ≤ u i ∧ u i < b ∧ L.At p (u i) (vote c i (team c p))
  result : d = true ↔ ∀ i ∈ l, p = c ∨ p = i → answer L c i p (u i) = true
  only : ∀ k x, L.At p k x → a ≤ k → k < b →
    ∃ i ∈ l, (p = c ∨ p = i) ∧ k = u i ∧ x = vote c i (team c p)

theorem poll_spec (hl : l.Nodup) (h : L.Did p (poll c p l) a b d) :
    ∃ u, Matches L c p l a b d u := by
  induction l generalizing a b d with
  | nil =>
    rw [poll] at h
    refine ⟨fun _ => 0,by simp,by simp [← h.ret.1],?_⟩
    exact fun k x hx ha hb => (h.ret.2 k ha hb x hx).elim
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [poll] at h
    split at h
    next hp =>
      obtain ⟨t,g,r,ht,quiet,h⟩ := h.step
      obtain ⟨e,m,hr,h⟩ := h.split
      obtain ⟨u,hu⟩ := ih hl hr
      have hd : (answer L c i p t && e) = d := h.ret.1
      refine ⟨update u i t,?_,?_,?_⟩
      · intro j hj hq
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [update_self]; exact ⟨g,r,ht⟩
        · rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          obtain ⟨hj,hk,hx⟩ := hu.played j hj hq
          exact ⟨by omega,lt_of_lt_of_le hk h.le,hx⟩
      · rw [← hd,Bool.and_eq_true,hu.result]
        constructor
        · rintro ⟨h₁,h₂⟩ j hj hq
          rcases List.mem_cons.mp hj with rfl | hj
          · rwa [update_self]
          · rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
            exact h₂ j hj hq
        · intro hh
          refine ⟨by simpa using hh i (by simp) hp,?_⟩
          intro j hj hq
          have ne : j ≠ i := by rintro rfl; contradiction
          simpa [ne] using hh j (List.mem_cons_of_mem _ hj) hq
      · intro k x hx ha hb
        rcases lt_trichotomy k t with hk | rfl | hk
        · exact (quiet k ha hk _ hx).elim
        · exact ⟨i,by simp,hp,by simp,(hx.unique ht).2⟩
        · by_cases hm : k < m
          · obtain ⟨j,hj,hq,he,hx⟩ := hu.only k x hx hk hm
            have ne : j ≠ i := by rintro rfl; contradiction
            exact ⟨j,List.mem_cons_of_mem _ hj,hq,by rwa [update_of_ne ne],hx⟩
          · exact (h.ret.2 k (by omega) hb _ hx).elim
    next hp =>
      obtain ⟨u,hu⟩ := ih hl h
      refine ⟨u,?_,?_,?_⟩
      · intro j hj hq
        rcases List.mem_cons.mp hj with rfl | hj
        · contradiction
        · exact hu.played _ hj hq
      · rw [hu.result]
        simp [hp]
      · intro k x hx ha hb
        obtain ⟨j,hj,hq,he,ht⟩ := hu.only k x hx ha hb
        exact ⟨j,List.mem_cons_of_mem _ hj,hq,he,ht⟩

end Bank

end TruthMines.Results.TwoShotSeparation
