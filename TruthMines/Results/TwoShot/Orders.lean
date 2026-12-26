module

public import TruthMines.Results.TwoShot.Lockstep

/-!
# Building a release order with a distinguished first process
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

noncomputable def enlist (w p : P) : Program P T (List P) :=
  .ask (submit w (.order w) .blank) fun l =>
    .done (if p = w then [w] else w :: ((select (.order w) l).map Prod.fst ++ [p]))

theorem enlist_cost (w p : P) : Budget (T := T) (Only (.order w)) 1 0 (enlist w p) :=
  submit_cost rfl (m := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)

noncomputable def entries (L : Log P T) (w : P) (t : ℕ) :=
  (channel L w (.order w) t).map Prod.fst

variable {w p : P} {t : ℕ} {u : P → ℕ} {l : P → List P}

theorem entered (hL : Start L) (ht : t ≤ L.len)
    (hp : p ∈ entries L w t) : p ≠ w ∧ ∃ s < t, ∃ d, L.At p s (submit w (.order w) d) := by
  obtain ⟨⟨q,d⟩,hq,he⟩ := List.mem_map.mp hp
  change q = p at he
  subst q
  obtain ⟨hn,s,hs,hh⟩ := came hL ht hq
  exact ⟨hn,s,hs,_,hh⟩

theorem unique_entries (hL : Start L) (ht : t ≤ L.len)
    (hu : ∀ p s d, L.At p s (submit w (.order w) d) → s = u p) :
    (entries L w t).Nodup := by
  induction t with
  | zero => simp [entries,channel,hL.2]; exact List.nodup_nil
  | succ t ih =>
    specialize ih (by omega)
    rcases arrival ht w (.order w) with eq | ⟨p,v,_,hp,eq⟩
    · simpa only [entries,eq] using ih
    · have hnot : p ∉ entries L w t := by
        intro h
        obtain ⟨_,s,hs,d,hd⟩ := entered hL (by omega) h
        exact hs.ne ((hu p s d hd).trans (hu p t v hp).symm)
      simpa only [entries,eq,List.map_append,List.map_singleton,List.concat_eq_append] using
        List.Nodup.concat hnot ih

structure Chain (a b : P → ℕ) (w : P) (l : P → List P) (H : List P) : Prop where
  full : Full H
  pre : ∀ p, l p <+: H
  self : ∀ p, p ∈ l p
  earlier : ∀ p q, q ∈ l p → q ≠ w → a q < b p

theorem enlist_spec (hL : Start L)
    (h : All L (Only (.order w)) (fun p => enlist w p) a b l) :
    ∃ H, Chain a b w l H := by
  have hh (p : P) : ∃ t, (a p ≤ t ∧ t < b p) ∧ L.At p t (submit w (.order w) .blank) ∧
        L.Quiet p (a p) t ∧ L.Quiet p (t+1) (b p) ∧
        l p = if p = w then [w] else w :: (entries L w t ++ [p]) := by
    obtain ⟨t,g,k,ht,r,s⟩ := seenLog (h.run p trivial)
    refine ⟨t,⟨g,k⟩,ht,r,s.ret.2,?_⟩
    have e := s.ret.1.symm
    by_cases he : p = w
    · rw [ite_eq_left he] at e ⊢; exact e
    · rw [ite_eq_right he] at e ⊢; erw [ite_eq_right he] at e; exact e
  choose u hu using hh
  have uniq (p : P) (t : ℕ) (d : Data P T) (ht : L.At p t (submit w (.order w) d)) : t = u p := by
    obtain ⟨_,g,k⟩ := h.cover p t _ ht _ rfl rfl
    obtain ⟨_,he,r,s,_⟩ := hu p
    exact (one he r s ht g k).1
  refine ⟨w :: entries L w L.len,⟨?_,?_⟩,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun hw => (entered hL le_rfl hw).1 rfl,
      unique_entries hL le_rfl uniq⟩
  · intro p
    by_cases hp : p = w
    · exact List.mem_cons.mpr (.inl hp)
    · have he := (hu p).2.1
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,included he hp he.1 le_rfl,rfl⟩)
  · intro p
    rw [(hu p).2.2.2.2]
    split
    · exact ⟨entries L w L.len,rfl⟩
    next hp =>
      have he := (hu p).2.1
      have h := (grows w (.order w) (a := u p+1) he.1 le_rfl).map Prod.fst
      rw [posted he hp,List.map_append,List.map_singleton] at h
      obtain ⟨r,hr⟩ := h
      exact ⟨r,congrArg (List.cons w) hr⟩
  · intro p
    rw [(hu p).2.2.2.2]
    split
    next he => simp [he]
    next => simp
  · intro p q hq hne
    obtain ⟨⟨g,k⟩,he,_,_,hl⟩ := hu p
    rw [hl] at hq
    split at hq
    · exact (hne (List.mem_singleton.mp hq)).elim
    rw [List.mem_cons,List.mem_append,List.mem_singleton] at hq
    rcases hq with h | h | h
    · contradiction
    · obtain ⟨_,s,hs,d,hd⟩ := entered hL he.1.le h
      rw [uniq _ _ _ hd] at hs
      exact lt_of_le_of_lt (hu q).1.1 (hs.trans k)
    · subst q; omega

end Wire

end TruthMines.Results.TwoShot
