module

public import TruthMines.Results.TwoShot.Observe

/-!
# A prefix rule from releasing one reply at a time
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id} {n : ℕ}

namespace Site

def blocks (n : ℕ) (l : List P) := l.flatMap (List.replicate n)

theorem mem_blocks {l : List P} {p : P} (h : p ∈ blocks n l) : p ∈ l := by
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp h
  rw [(List.mem_replicate.mp hp).2]
  exact hj

theorem drop_left {l m : List P} {j p : P} (h : Before (l ++ m) j p) :
    (j ∈ l ∧ p ∈ l ++ m) ∨ Before m j p := by
  obtain ⟨a,b,e,hp⟩ := h
  have hm : p ∈ l ++ m := by rw [e]; exact List.mem_append_right _ hp
  by_cases hj : j ∈ l
  · exact Or.inl ⟨hj,hm⟩
  right
  clear hm
  induction l generalizing a with
  | nil => exact ⟨a,b,e,hp⟩
  | cons k l ih =>
    cases a with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
      exact (hj (by simp [e])).elim
    | cons l' a =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact ih a e.2 (fun h => hj (List.mem_cons_of_mem _ h))

theorem before_blocks {l : List P} {j p : P} (h : Before (blocks n l) j p) :
    Before l j p := by
  induction l with
  | nil =>
    obtain ⟨a,b,e,_⟩ := h
    simp [blocks] at e
  | cons k l ih =>
    change Before (List.replicate n k ++ blocks n l) _ _ at h
    rcases drop_left h with ⟨hj,hp⟩ | he
    · have eq := (List.mem_replicate.mp hj).2
      subst j
      exact ⟨[],l,rfl,mem_blocks (n := n) hp⟩
    · obtain ⟨u,v,e,hv⟩ := ih he
      exact ⟨k :: u,v,by simp [e],hv⟩

theorem prepared {y : Config P K Bool} (hb : y.Bound n) (i : K.Id)
    {p : P} {l : List P} (hp : p ∈ l) : ((y.drive i (blocks n l)).pc p).Gate i := by
  induction l generalizing y with
  | nil => contradiction
  | cons j l ih =>
    change ((y.drive i (List.replicate n j ++ blocks n l)).pc p).Gate i
    rw [Config.drive_append]
    rcases List.mem_cons.mp hp with rfl | h
    · have hg := Config.gate_solo hb p i
      rwa [Config.drive_gate hg]
    · exact ih (Config.drive_bound hb _ _) h

noncomputable def picks (i : K.Id) (y : Config P K Bool) : Queries P (K.obj i) :=
  fun p => (y.pc p).choiceAt i

noncomputable def rule (u : Site P K i n) : Rule P (K.obj i) where
  pick l r := picks i ((u.bg r).drive i (blocks n l))
  stable := by
    rintro l _ r r' ⟨m,rfl⟩ _ hr j hj
    have e := u.same (A := {p | p ∈ l}) hr (l := blocks n l)
      (fun p hp => mem_blocks hp)
    have h := prepared (u.bg_bound r') i hj
    simp only [blocks,List.flatMap_append,Config.drive_append,picks]
    unfold blocks at h
    rw [Config.drive_gate h]
    exact congrArg (Tree.choiceAt i) (e.same _ hj)

theorem early (u : Site P K i n) (l : List P) (r : Replies P (K.obj i)) :
    u.race.Clear {p | p ∈ l} r (u.rule.pick l r) (Before l) :=
  clear (l := blocks n l) (fun _ hp => mem_blocks hp)
    (fun _ _ _ hp => before_blocks hp)
    (fun _ hp => ⟨prepared (u.bg_bound r) i hp,rfl⟩)

def Ready (i : K.Id) (y : Config P K Bool) : Prop := ∀ p, (y.pc p).Gate i

theorem good {u : Site P K i n} {l : List P} {r : Replies P (K.obj i)}
    (h : Ready i ((u.bg r).drive i l)) :
    u.race.Good r (picks i ((u.bg r).drive i l)) :=
  clear (l := l) (fun _ _ => Set.mem_univ _)
    (fun _ _ _ _ => trivial) (fun p _ => ⟨h p,rfl⟩)

end Site

end TruthMines.Results.TwoShot
