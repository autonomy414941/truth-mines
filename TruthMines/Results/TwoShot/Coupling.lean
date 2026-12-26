module

public import TruthMines.Results.TwoShot.Outside

/-!
# Replaying the real and background computations

The background trees start just after the advertised first replies and
stop just before the second operations. A real execution can be ahead
or behind by one access per process.
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id} {n : ℕ}

structure Site (P : Type) (K : Kit) (i : K.Id) (n : ℕ) where
  src : Config P K Bool
  team : P → Bool
  split : src.Split team
  bound : src.Bound (n+1)
  twice : src.Twice
  a : P → (K.obj i).Op
  next : P → (K.obj i).Reply → Tree P K Bool
  ready : ∀ p, src.pc p = .ask (.use i (a p)) (next p)

namespace Site

variable {u : Site P K i n} {v : P → Option (K.obj i).Reply}
    {b : Bool} {F S : Set P} {s : (K.obj i).State} {y : Config P K Bool}

def race (u : Site P K i n) : Contest P (K.obj i) :=
  ⟨u.src.mem.cells i,u.a,u.team,u.split.onto⟩

def bg (u : Site P K i n) (r : Replies P (K.obj i)) : Config P K Bool :=
  ⟨u.src.mem,fun p => u.next p (r p)⟩

theorem bg_bound (u : Site P K i n) (r : Replies P (K.obj i)) : (u.bg r).Bound n := by
  intro p
  have h := u.bound p
  rw [u.ready] at h
  exact h.tail (r p)

theorem bg_twice (u : Site P K i n) (r : Replies P (K.obj i)) : (u.bg r).Twice := by
  intro p j
  have h := u.twice p j
  rw [u.ready] at h
  exact h.tail (r p)

theorem last_visit (u : Site P K i n) (r : Replies P (K.obj i)) (p : P) :
    ((u.bg r).pc p).Limit i 1 := by
  have h := u.twice p i
  rw [u.ready] at h
  obtain ⟨k,hk,hf⟩ := h
  rw [Call.cost_here] at hk
  exact (hf (r p)).mono (by omega)

def Lift (u : Site P K i n) (v : P → Option (K.obj i).Reply) (b : Bool)
    (F S : Set P) (s : (K.obj i).State) (y : Config P K Bool) : Prop :=
  ∃ z : Config P K Bool, z.Bound (n+1) ∧ (F = ∅ → z = u.src) ∧
    (F ≠ ∅ → ∀ d, z.Possible d → d = b) ∧
    Away i z.mem y.mem ∧ z.mem.cells i = s ∧
    (∀ p, p ∉ F → z.pc p = u.src.pc p) ∧
    (∀ p ∈ F, p ∉ S → z.pc p = y.pc p) ∧
    ∀ p ∈ S, z.pc p = (y.pc p).after i (v p)

theorem initial (u : Site P K i n) (r : Replies P (K.obj i))
    (v : P → Option (K.obj i).Reply) (b : Bool) :
    u.Lift v b ∅ ∅ u.race.start (u.bg r) :=
  ⟨u.src,u.bound,fun _ => rfl,fun h => (h rfl).elim,Away.refl _ _,rfl,
    fun _ _ => rfl,by simp,by simp⟩

theorem Lift.pause (h : u.Lift v b F S s y) (p : P) (hp : p ∈ F) (hn : p ∉ S) :
    u.Lift v b F S s (y.pause i p) := by
  by_cases hg : (y.pc p).Gate i
  · rwa [Config.pause,ite_eq_left hg]
  obtain ⟨z,hb,_,hc,ha,hs,hf,hu,hd⟩ := h
  have he := hu p hp hn
  cases e : y.pc p with
  | done => exact (hg (by rw [e]; trivial)).elim
  | ask c k =>
    rw [e] at hg
    obtain ⟨hm,hr,hk⟩ := ha.eval p (show ¬c.Here i from hg)
    have ez := he.trans e
    have ne : F ≠ ∅ := by intro hf; simp [hf] at hp
    refine ⟨z.move p,hb.next _,fun h => (ne h).elim,fun _ d hd =>
      hc ne d hd.of_next,?_,?_,?_,?_,?_⟩
    · rw [Config.moved ez,Config.pause,ite_eq_right (by rw [e]; exact hg),Config.moved e]
      exact hm
    · rw [Config.moved ez]; exact hk.trans hs
    · intro j hj
      rw [Config.other (show j ≠ p by rintro rfl; contradiction),hf j hj]
    · intro j hj hnj
      by_cases eq : j = p
      · subst j
        rw [Config.moved ez,Config.pause,ite_eq_right (by rw [e]; exact hg),Config.moved e]
        simp only [update_self,hr]
      · rw [Config.other eq,Config.pause_other eq,hu j hj hnj]
    · intro j hj
      have ne' : j ≠ p := by rintro rfl; contradiction
      rw [Config.other ne',Config.pause_other ne',hd j hj]

theorem Lift.drive (h : u.Lift v b F S s y) {l : List P}
    (hu : ∀ p ∈ l, p ∈ F ∧ p ∉ S) : u.Lift v b F S s (y.drive i l) := by
  induction l generalizing y with
  | nil => exact h
  | cons p l ih =>
    obtain ⟨hf,hs⟩ := hu p (by simp)
    exact ih (h.pause p hf hs) (fun q hq => hu q (List.mem_cons_of_mem _ hq))

theorem Lift.first (h : u.Lift v b F S s y) (p : P) (hp : p ∉ F) (hn : p ∉ S)
    (hw : F = ∅ → u.team p = b)
    (he : y.pc p = u.next p (((K.obj i).run (u.a p) s).2)) :
    u.Lift v b (insert p F) S ((K.obj i).run (u.a p) s).1 y := by
  obtain ⟨z,hb,h0,hc,ha,hs,hf,hu,hd⟩ := h
  have ez := (hf p hp).trans (u.ready p)
  refine ⟨z.move p,hb.next _,fun e => ((Set.insert_nonempty p F).ne_empty e).elim,?_,?_,?_,?_,?_,?_⟩
  · intro _ d hd
    by_cases e : F = ∅
    · rw [h0 e] at hd
      exact (u.split.fixed p d hd).trans (hw e)
    · exact hc e d hd.of_next
  · rw [Config.moved ez]
    exact ha.use _ p
  · rw [Config.moved ez]
    simp [Call.eval,hs]
  · intro j hj
    rw [Set.mem_insert_iff,not_or] at hj
    rw [Config.other hj.1,hf j hj.2]
  · rintro j (rfl | hj) hj'
    · rw [Config.moved ez]
      simp only [update_self,Call.eval,hs,he]
    · rw [Config.other (show j ≠ p by rintro rfl; contradiction),hu j hj hj']
  · intro j hj
    rw [Config.other (show j ≠ p by rintro rfl; contradiction),hd j hj]

theorem Lift.second (h : u.Lift v b F S s y) (p : P) (hp : p ∈ F) (hn : p ∉ S)
    (hg : (y.pc p).Gate i)
    (hr : ((K.obj i).probe s ((y.pc p).choiceAt i)).2 = v p) :
    u.Lift v b F (insert p S) ((K.obj i).probe s ((y.pc p).choiceAt i)).1 y := by
  obtain ⟨z,hb,_,hc,ha,hs,hf,hu,hd⟩ := h
  have ez := hu p hp hn
  have ne : F ≠ ∅ := by intro hf; simp [hf] at hp
  refine ⟨z.move p,hb.next _,fun h => (ne h).elim,fun _ d hd =>
    hc ne d hd.of_next,?_,?_,?_,?_,?_⟩
  · cases e : y.pc p with
    | done => rwa [Config.frozen (ez.trans e)]
    | ask c k =>
      rw [e] at hg
      obtain ⟨a,rfl⟩ := (show c.Here i from hg)
      rw [Config.moved (ez.trans e)]
      exact ha.use _ p
  · cases e : y.pc p with
    | done => rw [Config.frozen (ez.trans e)]; exact hs
    | ask c k =>
      rw [e] at hg
      obtain ⟨a,rfl⟩ := (show c.Here i from hg)
      rw [Config.moved (ez.trans e)]
      simp [Call.eval,hs,Tree.choiceAt,Object.probe]
  · intro j hj
    rw [Config.other (show j ≠ p by rintro rfl; contradiction),hf j hj]
  · intro j hj hnj
    rw [Set.mem_insert_iff,not_or] at hnj
    rw [Config.other hnj.1,hu j hj hnj.2]
  · intro j hj
    by_cases e : j = p
    · subst j
      cases eq : y.pc p with
      | done => rw [Config.frozen (ez.trans eq),ez,eq]; rfl
      | ask c k =>
        rw [eq] at hg
        obtain ⟨a,rfl⟩ := (show c.Here i from hg)
        rw [Config.moved (ez.trans eq),← hr,eq]
        simp only [Call.eval,hs,update_self,Tree.choiceAt,Call.use_query,Object.probe,
          Tree.after_use]
    · rw [Config.other e,hd j ((Set.mem_insert_iff.mp hj).resolve_left e)]

end Site

end TruthMines.Results.TwoShot
