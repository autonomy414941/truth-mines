module

public import TruthMines.Results.Interference.Mixed

/-!
# A state-dependent interference rule

The order is fixed on events. Compatibility can depend on the
current contents of memory. It only has to persist through a third
event compatible with both members of the pair. Replies to the
callers are unrestricted.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

/-- Precedence signifies that the second change erases the first.
If neither precedence holds, compatible changes must commute. -/
structure Rule {E V : Type} (u : E → V → V) where
  prior : E → E → Prop
  strict : IsStrictOrder E prior
  compat : V → E → E → Prop
  symm : ∀ {m i j}, compat m i j → compat m j i
  erase : ∀ {m i j}, compat m i j → prior i j → u j (u i m) = u j m
  commute : ∀ {m i j}, compat m i j → ¬prior i j → ¬prior j i →
    u i (u j m) = u j (u i m)
  persist : ∀ {m i j k}, compat m i j → compat m k i → compat m k j →
    compat (u k m) i j

attribute [instance] Rule.strict

variable {E V X : Type} [DecidableEq E] {u : E → V → V} {s a b : Finset E}
  {m : V} {i j : E}

namespace Rule

variable {R : Rule u}

def Ready (R : Rule u) (s : Finset E) (i : E) :=
  i ∈ s ∧ ∀ j ∈ s, ¬ R.prior j i

omit [DecidableEq E] in
theorem initial (r : E → E → Prop) [IsStrictOrder E r] (h : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, ¬ r j i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty h).elim
  | insert x s hx ih =>
    by_cases g : s.Nonempty
    · obtain ⟨i,hi,lo⟩ := ih g
      by_cases e : r x i
      · refine ⟨x,mem_insert_self ..,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact irrefl _
        exact fun f => lo _ hj (trans_of r f e)
      refine ⟨i,mem_insert_of_mem hi,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact e
      exact lo j hj
    rw [not_nonempty_iff_eq_empty.mp g]
    exact ⟨x,mem_insert_self ..,by simp [show ¬ r x x from irrefl _]⟩

omit [DecidableEq E] in
theorem ready (R : Rule u) (h : s.Nonempty) : ∃ i, R.Ready s i :=
  initial R.prior h

noncomputable def visit (R : Rule u) (f : E → X → X) (s : Finset E) (x : X) : X := by
  classical
  exact if h : s.Nonempty then
    let i := (R.ready h).choose
    R.visit f (s.erase i) (f i x)
  else x
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (R.ready h).choose_spec.1

theorem visit_empty (R : Rule u) (f : E → X → X) (x : X) : R.visit f ∅ x = x := by
  rw [visit]; simp

theorem visit_first (R : Rule u) (f : E → X → X) (x : X) (h : s.Nonempty) :
    R.visit f s x =
      R.visit f (s.erase (R.ready h).choose) (f (R.ready h).choose x) := by
  rw [visit,dite_eq_left h]

def Fits (R : Rule u) (m : V) (s : Finset E) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R.compat m i j

omit [DecidableEq E] in
theorem Fits.sub (h : R.Fits m s) (sub : a ⊆ s) : R.Fits m a :=
  fun i hi j hj => h i (sub hi) j (sub hj)

theorem Fits.after (h : R.Fits m s) (hi : i ∈ s) : R.Fits (u i m) (s.erase i) := by
  intro j hj k hk ne
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  exact R.persist (h _ hj _ hk ne) (h _ hi _ hj ji.symm) (h _ hi _ hk ki.symm)

theorem Fits.finish (h : R.Fits m s) (sub : a ⊆ s) :
    R.Fits (R.visit u a m) (s \ a) := by
  induction a using Finset.strongInductionOn generalizing s m with
  | _ a ih =>
    by_cases ha : a.Nonempty
    · let i := (R.ready ha).choose
      have hi : i ∈ a := (R.ready ha).choose_spec.1
      rw [visit_first R u m ha,← Batch.diff_left hi]
      exact ih (a.erase i) (erase_ssubset hi) (h.after (sub hi)) (erase_subset_erase i sub)
    rw [not_nonempty_iff_eq_empty.mp ha,visit_empty,sdiff_empty]
    exact h

theorem Ready.erase (h : R.Ready s i) (ne : i ≠ j) : R.Ready (s.erase j) i :=
  ⟨mem_erase_of_ne_of_mem ne h.1,fun k hk => h.2 k (mem_erase.mp hk).2⟩

/-- All linear extensions give the same contents of shared memory. -/
theorem first (h : R.Fits m s) (hi : R.Ready s i) :
    R.visit u s m = R.visit u (s.erase i) (u i m) := by
  induction s using Finset.strongInductionOn generalizing m i with
  | _ s ih =>
    have hs : s.Nonempty := ⟨i,hi.1⟩
    let j := (R.ready hs).choose
    have hj : R.Ready s j := (R.ready hs).choose_spec
    rw [visit_first R u m hs]
    change R.visit u (s.erase j) (u j m) = _
    by_cases e : i = j
    · rw [e]
    rw [ih _ (erase_ssubset hj.1) (h.after hj.1) (hi.erase e),
      ih _ (erase_ssubset hi.1) (h.after hi.1) (hj.erase (Ne.symm e)),
      erase_right_comm,R.commute (h _ hi.1 _ hj.1 e) (hj.2 _ hi.1) (hi.2 _ hj.1)]

theorem divide (h : R.Fits m s) (sub : a ⊆ s) (lo : Batch.Lower R.prior s a) :
    R.visit u s m = R.visit u (s \ a) (R.visit u a m) := by
  induction a using Finset.strongInductionOn generalizing s m with
  | _ a ih =>
    by_cases ha : a.Nonempty
    · obtain ⟨i,hi⟩ := R.ready ha
      have hs : R.Ready s i := ⟨sub hi.1,
        fun j hj e => hi.2 j (lo j hj ⟨i,hi.1,e⟩) e⟩
      rw [first h hs,first (h.sub sub) hi,← Batch.diff_left hi.1]
      apply ih _ (erase_ssubset hi.1) (h.after hs.1) (erase_subset_erase i sub)
      exact fun j hj e => mem_erase.mpr ⟨(mem_erase.mp hj).1,
        lo _ (mem_erase.mp hj).2 (e.mono (erase_subset ..))⟩
    rw [not_nonempty_iff_eq_empty.mp ha,visit_empty,sdiff_empty]

private theorem erased_first (h : R.Fits m s) (hi : R.Ready s i)
    (over : Batch.Below R.prior i s) :
    R.visit u (s.erase i) (u i m) = R.visit u (s.erase i) m := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    obtain ⟨k,hk,hik⟩ := over
    have ne : k ≠ i := fun e => irrefl i (e ▸ hik : R.prior i i)
    obtain ⟨j,hj⟩ := R.ready (s := s.erase i) ⟨k,mem_erase_of_ne_of_mem ne hk⟩
    obtain ⟨ji,hjs⟩ := mem_erase.mp hj.1
    have hc := h _ hi.1 _ hjs ji.symm
    rw [first (h.after hi.1) hj,first (h.sub (erase_subset i s)) hj]
    by_cases e : R.prior i j
    · rw [R.erase hc e]
    rw [← R.commute hc e (hi.2 j hjs),erase_right_comm]
    have kj : k ≠ j := fun he => e (he ▸ hik)
    exact ih _ (erase_ssubset hjs) (h.after hjs) (hi.erase ji.symm)
      ⟨k,mem_erase_of_ne_of_mem kj hk,hik⟩

theorem forget (h : R.Fits m s) (hi : i ∈ Batch.loose R.prior False s) :
    R.visit u s m = R.visit u (s.erase i) m := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    obtain ⟨his,hb⟩ := Batch.mem_loose.mp hi
    have over := hb.resolve_left id
    obtain ⟨j,hj⟩ := R.ready (s := s) ⟨i,his⟩
    by_cases e : i = j
    · subst j
      exact (first h hj).trans (erased_first h hj over)
    rw [first h hj,first (h.sub (erase_subset i s)) (hj.erase (Ne.symm e)),erase_right_comm]
    apply ih _ (erase_ssubset hj.1) (h.after hj.1)
    obtain ⟨k,hk,hik⟩ := over
    have kj : k ≠ j := fun he => hj.2 _ his (he ▸ hik)
    exact Batch.mem_loose.mpr ⟨mem_erase_of_ne_of_mem e his,
      .inr ⟨k,mem_erase_of_ne_of_mem kj hk,hik⟩⟩

end Rule

end TruthMines.Results.Interference
