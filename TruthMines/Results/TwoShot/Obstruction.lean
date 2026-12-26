module

public import TruthMines.Results.TwoShot.Blocks

/-!
# A disconnected set of choices already solves consensus

Label a process's second query by the component it can be part of. The
label is unambiguous because any two complete vectors sharing a coordinate
are joined. If two orders give different labels, the truncated background
computation alone has a split, with strictly smaller local depth.
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical
open Relation

variable {P : Type} {K : Kit} {i : K.Id} {n : ℕ}

namespace Site

variable (u : Site P K i n) (r : Replies P (K.obj i)) (l : List P)

def Linked (q : Queries P (K.obj i)) :=
  ReflTransGen (u.race.Join r) (u.rule.pick l r) q

noncomputable def label (p : P) (a : Option (K.obj i).Op) : Bool :=
  decide (∃ q, u.race.Good r q ∧ u.Linked r l q ∧ q p = a)

theorem color {q : Queries P (K.obj i)} (h : u.race.Good r q) (p : P) :
    u.label r l p (q p) = decide (u.Linked r l q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [label,decide_eq_true_eq]
  constructor
  · rintro ⟨q',hg,hc,he⟩
    exact ReflTransGen.tail hc ⟨hg,h,p,he⟩
  · exact fun he => ⟨q,h,he,rfl⟩

noncomputable def shorter := (u.bg r).crop i (u.label r l)

theorem final_color {s : List P} (h : Ready i ((u.bg r).drive i s)) (p : P) :
    ((u.shorter r l).run s).pc p =
      .done (decide (u.Linked r l (picks i ((u.bg r).drive i s)))) := by
  rw [← u.color r l (good h) p]
  unfold shorter
  rw [← Config.drive_crop]
  exact Tree.stop_done (h p) _

theorem prepared_all (hl : Full l) : Ready i ((u.bg r).drive i (blocks n l)) :=
  fun p => prepared (u.bg_bound r) i (hl.2 p)

theorem safe (hl : Full l) : (u.shorter r l).Safe := by
  intro s j k d e hj hk
  let t := blocks n l
  have h : Ready i ((u.bg r).drive i (s ++ t)) := by
    rw [Config.drive_append]
    exact fun p => prepared (Config.drive_bound (u.bg_bound r) i s) i (hl.2 p)
  have f := u.final_color r l h
  have dj := Config.retain hj t
  have ek := Config.retain hk t
  rw [← Config.run_append,f j] at dj
  rw [← Config.run_append,f k] at ek
  exact (Tree.done.inj dj).symm.trans (Tree.done.inj ek)

theorem both (hl : Full l) {m : List P} (hm : Full m)
    (bad : ¬u.Linked r l (u.rule.pick m r)) : (u.shorter r l).Both := by
  obtain ⟨p,_⟩ := u.split.onto true
  rintro (_|_)
  · refine ⟨blocks n m,p,?_⟩
    rw [u.final_color r l (u.prepared_all r m hm)]
    exact congrArg Tree.done (decide_eq_false bad)
  · refine ⟨blocks n l,p,?_⟩
    rw [u.final_color r l (u.prepared_all r l hl)]
    exact congrArg Tree.done (decide_eq_true ReflTransGen.refl)

theorem smaller [Fintype P] (hl : Full l) {m : List P} (hm : Full m)
    (bad : ¬u.Linked r l (u.rule.pick m r)) :
    ∃ y : Config P K Bool, y.Bound n ∧ y.Twice ∧ ∃ t, y.Split t :=
  (u.both r l hl hm bad).critical (u.safe r l hl)
    (fun p => ((u.bg_bound r) p).stopAt _ _)
    (fun p a => ((u.bg_twice r) p a).stopAt _ _)

end Site

end TruthMines.Results.TwoShot

namespace TruthMines.Core.Distributed.SharedMemory.Config

open Function
open scoped Classical
open TruthMines.Results.TwoShot

theorem Split.passes {P : Type} {K : Kit} {n : ℕ} [Fintype P]
    {x : Config P K Bool} {team : P → Bool}
    (h : x.Split team) (hb : x.Bound n) (ht : x.Twice) :
    ∃ i : K.Id, Pass P (K.obj i) := by
  induction n generalizing x team with
  | zero =>
    obtain ⟨i,_⟩ := h.onto true
    obtain ⟨c,f,e⟩ := h.active i
    have := hb i
    simp [e,Tree.Short] at this
  | succ n ih =>
    obtain ⟨i,hg⟩ := h.location hb
    choose a f hf using hg
    let u : Site P K i n := ⟨x,team,h,hb,ht,a,f,hf⟩
    by_cases hw : Passes u.race u.rule
    · exact ⟨i,u.race,u.rule,hw⟩
    have miss : ¬ ∀ l m : List P, Full l → Full m → ∀ r,
        u.Linked r l (u.rule.pick m r) := fun H => hw ⟨fun l _ => u.early l,H⟩
    push Not at miss
    obtain ⟨l,m,hl,hm,r,bad⟩ := miss
    obtain ⟨y,hy,hq,t,h'⟩ := u.smaller r l hl hm bad
    exact ih h' hy hq

end TruthMines.Core.Distributed.SharedMemory.Config

namespace TruthMines.Results.TwoShot.Config.Split
export Core.Distributed.SharedMemory.Config.Split (passes)
end TruthMines.Results.TwoShot.Config.Split
