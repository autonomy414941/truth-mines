module

public import TruthMines.Results.TwoShot.Coupling

/-!
# All orders permitted by the observation test really can be replayed
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id} {n : ℕ}

theorem Before.left {j p : P} {l : List P} (h : Before l j p) (v : List P) :
    Before (l ++ v) j p := by
  obtain ⟨a,b,rfl,hp⟩ := h
  exact ⟨a,b ++ v,by simp, by simp only [List.mem_cons,List.mem_append] at hp ⊢; exact hp.imp_right Or.inl⟩

private theorem cut (l : List P) (p : P) :
    ∃ a b, l = a ++ b ∧ p ∉ a ∧ ∀ j ∈ b, Before l p j := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons j l ih =>
    by_cases h : j = p
    · subst j
      exact ⟨[],p :: l,rfl,by simp,fun _ e => ⟨[],l,rfl,e⟩⟩
    obtain ⟨a,b,rfl,hn,hp⟩ := ih
    refine ⟨j :: a,b,rfl, by simp [hn,Ne.symm h],?_⟩
    intro k hk
    obtain ⟨u,v,he,hu⟩ := hp k hk
    exact ⟨j :: u,v,by simp [he],hu⟩

namespace Contest

theorem Hist.sub {T : Object} {x : Contest P T} {r : Replies P T} {q : Queries P T}
    {v : P → Option T.Reply} {need : P → P → Prop} {b : Bool}
    {F S : Set P} {s : T.State} (h : x.Hist r q v need b F S s) : S ⊆ F := by
  induction h with
  | nil => exact Set.Subset.rfl
  | first _ _ _ _ _ ih => exact fun _ hp => .inr (ih hp)
  | second _ _ hi _ _ _ ih =>
    rintro p (rfl | hp)
    · exact hi
    · exact ih hp

end Contest

namespace Site
variable {u : Site P K i n} {v : P → Option (K.obj i).Reply}
    {b : Bool} {F S : Set P} {s : (K.obj i).State} {need : P → P → Prop}
    {r : Replies P (K.obj i)} {q : Queries P (K.obj i)} {l : List P}

theorem replay (h : u.race.Hist r q v need b F S s)
    (ready : ∀ p ∈ l, p ∈ F)
    (req : ∀ p ∈ S, ∀ j, Before l j p → need j p)
    (gate : ∀ p ∈ S, (((u.bg r).drive i l).pc p).Gate i ∧
        q p = (((u.bg r).drive i l).pc p).choiceAt i) :
    u.Lift v b F S s ((u.bg r).drive i l) := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => exact u.initial r v b
    | cons p l => exact False.elim (ready p (by simp))
  | @first F S s hist p hp hw hr ih =>
    obtain ⟨a,t,rfl,hn,ht⟩ := cut l p
    have skip (j : P) (hj : j ∈ S) : j ∉ t :=
      fun h => hp (hist.req j hj p (req j hj p (ht j h)))
    have prep (j : P) (hj : j ∈ a) : j ∈ F := by
      have hj' := ready j (List.mem_append_left _ hj)
      exact (Set.mem_insert_iff.mp hj').resolve_left (by rintro rfl; contradiction)
    have hu := ih prep (fun j hj k hk => req j hj k (hk.left t)) (by
      intro j hj
      have g := gate j hj
      rwa [Config.drive_append,Config.drive_other (skip j hj)] at g)
    have hfirst := hu.first p hp (fun h => hp (hist.sub h)) hw (by
      rw [Config.drive_other hn]
      exact congrArg (u.next p) hr.symm)
    rw [Config.drive_append]
    exact hfirst.drive fun j hj => ⟨ready j (List.mem_append_right _ hj),
      fun h => skip j h hj⟩
  | second hist p hf hn hpr hr ih =>
    have hu := ih ready (fun j hj => req j (.inr hj)) (fun j hj => gate j (.inr hj))
    obtain ⟨hg,eq⟩ := gate p (.inl rfl)
    rw [eq] at hr ⊢
    exact hu.second p hf hn hg hr

end Site

end TruthMines.Results.TwoShot
