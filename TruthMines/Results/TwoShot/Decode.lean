module

public import TruthMines.Results.TwoShot.History

/-!
# Every history consistent with the final snapshot has the same winning team
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

variable {A : Atlas P T} {dec : Decode P T} {out : P → Bool}

variable {x : Contest P T} {B : Board P T} {p : P} {z : Option T.Reply} {win : Bool}
    {r : Replies P T} {q : Queries P T} {need : P → P → Prop}

theorem Possible.sent (h : Possible x B p z win) : p ∈ announced B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,_,h⟩ := h
  simp [announced,h p hp]

theorem Possible.restrict (h : Possible x B p z win) (ha : Accurate B r q need)
    {D : Set P} {c : Queries P T} {req : P → P → Prop}
    (hd : D ⊆ visible B) (hs : announced B ⊆ D)
    (hc : ∀ i ∈ D, q i = c i) (hw : ∀ j i, req j i → need j i) :
    x.CanSee D r c req p z win := by
  obtain ⟨F,S,s,r',q',v,need',g,hf,hp,hz,hr,hq⟩ := h
  have sent : S ⊆ announced B := by intro i hi; simp [announced,hq i hi]
  have eq (i : P) (hi : i ∈ S) : q' i = q i ∧ {j | need' j i} = {j | need j i} :=
    Data.action.inj ((hq i hi).symm.trans (ha.plan i (sent hi)))
  refine ⟨F,S,s,r',q',v,g.weaken ?_,hd.trans hf,sent.trans hs,hp,?_,?_,hz⟩
  · intro j i hi hj
    exact show j ∈ {j | need' j i} from (eq i hi).2.symm ▸ (show j ∈ {j | need j i} from hw j i hj)
  · intro i hi
    exact Data.answer.inj ((hr i (hd hi)).symm.trans (ha.answer i (hd hi)))
  · intro i hi
    exact (eq i hi).1.trans (hc i (hs (sent hi)))

theorem available_prefix {V J : Set P} {H : List P}
    (h : ∀ i ∈ J, ∀ j, Before H j i → j ∈ V) :
    ∃ l, l <+: H ∧ {i | i ∈ l} ⊆ V ∧ ∀ i ∈ J, i ∈ H → i ∈ l := by
  induction H with
  | nil => exact ⟨[],List.prefix_refl _,by simp,by simp⟩
  | cons p H ih =>
    by_cases hp : p ∈ V
    · obtain ⟨l,⟨s,hs⟩,hl,hi⟩ := ih (by
        rintro i hi j ⟨u,v,he,hm⟩
        exact h i hi j ⟨p :: u,v,congrArg (List.cons p) he,hm⟩)
      refine ⟨p :: l,⟨s,congrArg (List.cons p) hs⟩,?_,?_⟩
      · intro i hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hp
        · exact hl hm
      · intro i hj hm
        exact List.mem_cons.mpr ((List.mem_cons.mp hm).imp_right (hi i hj))
    · exact ⟨[],List.nil_prefix,by simp,
        fun i hi hm => (hp (h i hi p ⟨[],H,rfl,hm⟩)).elim⟩

theorem Compatible.unique {b c : Bool} (h : Compatible A r q need) (ha : Accurate B r q need)
    (hb : Possible A.x B p z b) (hc : Possible A.x B p z c) : b = c := by
  rcases h with ⟨hg,hu⟩ | ⟨H,hH,he,hn⟩
  · have hd : Set.univ ⊆ visible B := fun i _ => ha.seen p hb.sent i (hu i p)
    exact hg p z b c (hb.restrict ha hd (Set.subset_univ _) (fun _ _ => rfl) (fun j i _ => hu j i))
      (hc.restrict ha hd (Set.subset_univ _) (fun _ _ => rfl) (fun j i _ => hu j i))
  · obtain ⟨l,hl,hd,hs⟩ := available_prefix (H := H) (J := announced B) (V := visible B)
      (fun i hi j hij => ha.seen i hi j (hn j i hij))
    have hsub : announced B ⊆ {i | i ∈ l} := fun i hi => hs i hi (hH.2 i)
    have hq : ∀ i ∈ l, q i = A.f.pick l r i := by
      intro i hi
      rw [he]
      exact (A.f.stable hl hH.1 (fun _ _ => rfl) i hi).symm
    have hneed : ∀ j i, Before l j i → need j i := fun j i hij => hn j i (before_up hl hij)
    exact A.test.early l (hl.nodup hH.1) r p z b c
      (hb.restrict ha hd hsub hq hneed) (hc.restrict ha hd hsub hq hneed)

noncomputable def winner (x : Contest P T) (B : Board P T) (p : P) (z : Option T.Reply) : Bool :=
  decide (Possible x B p z true)

theorem winner_eq (h : Compatible A r q need) (ha : Accurate B r q need)
    (hp : Possible A.x B p z win) : winner A.x B p z = win := by
  cases win with
  | true => simp [winner,hp]
  | false =>
    have hn : ¬Possible A.x B p z true := fun hh => Bool.noConfusion (h.unique ha hp hh)
    simp [winner,hn]

end Wire

end TruthMines.Results.TwoShot
