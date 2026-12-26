module

public import TruthMines.Results.Interference.Execution

/-!
# When a participant need not be frozen

An event can remain unfrozen if it cannot be deleted and the other
events cannot change its reply. This criterion is hereditary on
subsets. It gives the same private state on both kinds of faces,
including a split that puts this event second.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace Protocol

variable {P D S U V : Type} [DecidableEq P] [DecidableEq U]
  {M : Protocol P D S U V} {R : Plan M}
  {x y : State P D S V} {s a b : Finset (P × U)} {e : P × U} {i : P}

/-- The second update cannot change the first operation's private reply. -/
def Unaffected (M : Protocol P D S U V) (e b : P × U) : Prop :=
  ∀ q u f, M.next e.1 q = .act u f → (∃ w, u w = e.2) → ∀ v, f (M.effect b v) = f v

def Stable (M : Protocol P D S U V) (R : Plan M)
    (s : Finset (P × U)) (e : P × U) : Prop :=
  ∀ b ∈ s, b ≠ e → ¬ R.prior e b ∧ M.Unaffected e b

omit [DecidableEq P] [DecidableEq U] in
theorem Stable.sub (h : M.Stable R s e) (sub : a ⊆ s) : M.Stable R a e :=
  fun b hb => h b (sub hb)

theorem Stable.kept (h : M.Stable R s e) (he : e ∈ s)
    {b} (hb : b ∈ Batch.loose R.prior False s) : e ∈ s.erase b := by
  obtain ⟨j,hj,hbj⟩ := (Batch.mem_loose.mp hb).2.resolve_left id
  refine mem_erase.mpr ⟨?_,he⟩
  rintro rfl
  have ne : j ≠ e := fun g => irrefl e (g ▸ hbj : R.prior e e)
  exact (h j hj ne).1 hbj

private theorem fixed_reply (stable : M.Stable R a e) (out : e ∉ a)
    {q : S} {u : V → U} {f : V → S} (hf : M.next e.1 q = .act u f)
    (hu : ∃ w, u w = e.2) (m : V) :
    f (R.visit M.effect a m) = f m := by
  induction a using Finset.strongInductionOn generalizing m with
  | _ a ih =>
    rcases a.eq_empty_or_nonempty with rfl | ha
    · rw [Rule.visit_empty]
    have hj := (R.ready ha).choose_spec.1
    have ne : (R.ready ha).choose ≠ e := fun he => out (he ▸ hj)
    rw [Rule.visit_first _ _ _ ha,
      ih _ (erase_ssubset hj) (stable.sub (erase_subset ..))
        (fun h => out (mem_erase.mp h).2),
      (stable _ hj ne).2 _ _ _ hf hu]

theorem Team.private_eq (h : M.Team x s) (fits : R.Fits x.mem s) (he : e ∈ s)
    (stable : M.Stable R s e) {u : V → U} {f : V → S} (hf : M.next e.1 (x.pc e.1) = .act u f)
    (hu : ∃ w, u w = e.2) :
    (M.batch R s x).pc e.1 = f x.mem := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    have hs : s.Nonempty := ⟨e,he⟩
    let j := (R.ready hs).choose
    have hj : j ∈ s := (R.ready hs).choose_spec.1
    have split : M.batch R s x = M.batch R (s.erase j) (M.step j.1 x) :=
      R.visit_first _ _ hs
    rw [split]
    by_cases eq : j = e
    · have out : ∀ b ∈ s.erase j, e.1 ≠ b.1 := by
        intro b hb heq
        have hbe := (h e he).unique (h b (mem_erase.mp hb).2) heq
        exact (mem_erase.mp hb).1 (hbe.symm.trans eq.symm)
      rw [M.batch_outside R _ out,eq]
      simp [step,hf]
    have diff : e.1 ≠ j.1 := fun k => eq ((h e he).unique (h j hj) k).symm
    have ok : R.Fits (M.step j.1 x).mem (s.erase j) := by
      rw [(h j hj).perform.1]; exact fits.after hj
    rw [ih _ (erase_ssubset hj) (h.after fits (R.ready hs).choose_spec) ok
      (mem_erase_of_ne_of_mem (Ne.symm eq) he)
      (stable.sub (erase_subset ..)) (by rw [other _ _ _ _ diff]; exact hf)]
    rw [(h j hj).perform.1,(stable _ hj eq).2 _ _ _ hf hu]

theorem Team.erase_pc (h : M.Team x s) (fits : R.Fits x.mem s) (hb : e ∈ Batch.loose R.prior False s)
    (safe : ∀ b ∈ s, b.1 = i → M.Stable R s b) :
    (M.batch R s x).pc i = (M.batch R (s.erase e) x).pc i := by
  by_cases out : ∀ b ∈ s, i ≠ b.1
  · rw [M.batch_outside R _ out,M.batch_outside R _ (fun b h => out b (mem_erase.mp h).2)]
  push Not at out
  obtain ⟨b,hb',rfl⟩ := out
  have g := safe b hb' rfl
  obtain ⟨u,f,hf,hu⟩ := h b hb'
  exact (h.private_eq fits hb' g hf ⟨_,hu⟩).trans
    (((h.sub (erase_subset e s)).private_eq (fits.sub (erase_subset ..))
      (g.kept hb' hb) (g.sub (erase_subset ..)) hf ⟨_,hu⟩).symm)

theorem Team.split_pc (h : M.Team x s) (fits : R.Fits x.mem s) (sub : a ⊆ s)
    (lo : Batch.Lower R.prior s a)
    (safe : ∀ b ∈ s, b.1 = i → M.Stable R s b) :
    (M.batch R s x).pc i = (M.batch R (s \ a) (M.batch R a x)).pc i := by
  by_cases out : ∀ b ∈ s, i ≠ b.1
  · rw [M.batch_outside R _ out,M.batch_outside R _ (fun b h => out b (mem_sdiff.mp h).1),
      M.batch_outside R _ (fun b h => out b (sub h))]
  push Not at out
  obtain ⟨b,hb,rfl⟩ := out
  have g := safe b hb rfl
  obtain ⟨u,f,hf,hu⟩ := h b hb
  rw [h.private_eq fits hb g hf ⟨_,hu⟩]
  by_cases ha : b ∈ a
  · have away : ∀ j ∈ s \ a, b.1 ≠ j.1 := by
      intro j hj he
      exact h.separate sub hj b ha he.symm
    rw [M.batch_outside R _ away,(h.sub sub).private_eq (fits.sub sub) ha (g.sub sub) hf ⟨_,hu⟩]
  have hr := mem_sdiff.mpr ⟨hb,ha⟩
  have hv := h.separate sub hr
  have hn : M.next b.1 ((M.batch R a x).pc b.1) = .act u f := by
    rwa [M.batch_outside R _ hv]
  have hm := ((h.sub sub).execute (fits.sub sub)).mem
  have ok : R.Fits (M.batch R a x).mem (s \ a) := by rw [hm]; exact fits.finish sub
  rw [(h.finish fits sub lo).private_eq ok hr (g.sub sdiff_subset) hn ⟨_,hu⟩,
    hm,fixed_reply (g.sub sub) ha hf ⟨_,hu⟩]

end Protocol

end TruthMines.Results.Interference
