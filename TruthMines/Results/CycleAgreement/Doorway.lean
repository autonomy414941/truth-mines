module

public import TruthMines.Results.CycleAgreement.Program

/-!
# The task prevents the two cyclic orientations
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

namespace Schedule

variable {k : ℕ} {s : Schedule k} {a : Port k → Port k} {i j : Port k}

theorem early (s : Schedule k) : ∃ i, s.Early i := by
  obtain ⟨i,_,h⟩ := exists_min_image univ s.close univ_nonempty
  refine ⟨i,?_⟩
  rintro ⟨j,hj⟩
  exact hj.not_ge ((s.ordered i (by decide : 1 < 2)).le.trans (h j (mem_univ _)))

theorem Early.le (e : s.Early i) (j : Port k) : s.post i < s.close j := by
  exact (s.ordered i (by decide : 0 < 1)).trans_le
    (le_of_not_gt (fun h => e ⟨j,h⟩))

theorem has_answers (s : Schedule k) (hk : 0 < k) : ∃ a, s.Legal a := by
  obtain ⟨i,hi⟩ := s.early
  exact ⟨fun _ => i,fun _ _ => hi,le_trans
    (card_le_one.mpr (by simp)) hk⟩

theorem Legal.some_elected (h : s.Legal a) : ∃ i, s.Elected a i := by
  have he : (univ.filter s.Early).Nonempty := by
    obtain ⟨i,hi⟩ := s.early
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,first⟩ := exists_min_image _ s.award he
  have e := (mem_filter.mp hi).2
  have z := h.valid i e
  exact ⟨_,z,i,e,rfl,(first (a i) (mem_filter.mpr ⟨mem_univ _,z⟩)).trans_lt
    (s.ordered _ (by decide : 3 < 4))⟩

theorem Warned.edge (h : s.Warned i) :
    s.post i < s.post (succ i) ∧ ∃ q, s.close q < s.post (succ i) := by
  obtain ⟨q,r,_,rfl,⟨seen,missing⟩,_⟩ := h
  have hl := le_of_not_gt missing
  refine ⟨(seen.trans (s.ordered q (by omega : 5+3*r < 6+3*r))).trans_le hl,q,?_⟩
  exact (s.ordered q (by omega : 2 < 6+3*r)).trans_le hl

theorem Legal.no_warning (h : s.Legal a) (all : ∀ i, s.Own a i) :
    ∀ i, ¬s.Warned i := by
  intro i hi
  have further (r : ℕ) : s.Warned (turn i r) := by
    induction r with
    | zero => simpa
    | succ r ih =>
      rw [turn_succ]
      rcases all (succ (turn i r)) with e|w
      · obtain ⟨j,hj⟩ := ih.edge.2
        exact (hj.not_ge (e.1.le j).le).elim
      · exact w
  obtain ⟨j,hj⟩ := h.some_elected
  obtain ⟨r,_,e⟩ := visit (succ i) j
  have hw : ∀ j, s.Warned j := fun b => by
    obtain ⟨m,_,rfl⟩ := visit i b
    exact further m
  rw [succ_turn,turn_succ] at e
  obtain ⟨q,hq⟩ := (hw (turn i r)).edge.2
  rw [e] at hq
  exact hq.not_ge (hj.1.le q).le

theorem Legal.mixed (h : s.Legal a) :
    (∃ i, s.Own a i) ∧ (∃ i, ¬ s.Own a i) := by
  obtain ⟨i,hi⟩ := h.some_elected
  refine ⟨⟨i,.inl hi⟩,?_⟩
  by_contra! all
  have cover : univ ⊆ (univ.filter s.Early).image a := by
    intro j _
    obtain ⟨q,hq,eq,_⟩ := ((all j).resolve_right (h.no_warning all j)).2
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩,eq⟩
  have := (card_le_card cover).trans h.bound
  simp [Port] at this

end Schedule

end TruthMines.Results.CycleAgreement
