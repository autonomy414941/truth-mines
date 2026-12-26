module

public import TruthMines.Results.TwoShot.Replay

/-!
# Recovering the winning team after a second reply
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id} {n : ℕ}

namespace Config

variable {x y : Config P K Bool} {A : Set P} {p : P} {l : List P}

structure Agree (A : Set P) (x y : Config P K Bool) : Prop where
  mem : x.mem = y.mem
  same : ∀ p ∈ A, x.pc p = y.pc p

theorem Agree.moveBoth (h : Agree A x y) (hp : p ∈ A) :
    Agree A (x.move p) (y.move p) := by
  have e := h.same p hp
  cases h' : x.pc p with
  | done =>
    rw [frozen h', frozen (e.symm.trans h')]
    exact h
  | ask c k =>
    rw [moved h',moved (e.symm.trans h')]
    refine ⟨by simp only [h.mem],?_⟩
    intro q hq
    by_cases eq : q = p
    · subst q; simp only [update_self,h.mem]
    · simp [eq,h.same q hq]

theorem Agree.driveBoth (h : Agree A x y) (hl : ∀ p ∈ l, p ∈ A) (i : K.Id) :
    Agree A (x.drive i l) (y.drive i l) := by
  induction l generalizing x y with
  | nil => exact h
  | cons p l ih =>
    rw [drive_cons,drive_cons]
    have hp := hl p (by simp)
    apply ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    unfold pause
    rw [h.same p hp]
    split
    · exact h
    · exact h.moveBoth hp

end Config

namespace Site
variable {u : Site P K i n} {r r' : Replies P (K.obj i)} {q : Queries P (K.obj i)}
    {A : Set P} {l : List P} {need : P → P → Prop}

theorem same (u : Site P K i n) (hr : ∀ p ∈ A, r' p = r p)
    (hl : ∀ p ∈ l, p ∈ A) :
    Config.Agree A ((u.bg r').drive i l) ((u.bg r).drive i l) :=
  Config.Agree.driveBoth (x := u.bg r') (y := u.bg r) ⟨rfl,fun p hp => congrArg (u.next p) (hr p hp)⟩ hl _

/-- The suffix after p's second action has the same private state and
the same memory off the distinguished object across all matching histories. -/
theorem witness (hl : ∀ p ∈ l, p ∈ A) (hn : ∀ p ∈ A, ∀ j, Before l j p → need j p)
    (hg : ∀ p ∈ A, (((u.bg r).drive i l).pc p).Gate i ∧
        q p = (((u.bg r).drive i l).pc p).choiceAt i)
    {p : P} {z : Option (K.obj i).Reply} {b : Bool}
    (h : u.race.CanSee A r q need p z b) :
    ∃ x : Config P K Bool, x.Bound (n+1) ∧ (∀ d, x.Possible d → d = b) ∧
      Away i x.mem ((u.bg r).drive i l).mem ∧
      x.pc p = (((u.bg r).drive i l).pc p).after i z ∧ (x.pc p).Limit i 0 := by
  obtain ⟨F,S,s,r',q',v,hist,ha,hs,hp,hr,hq,hz⟩ := h
  have he := u.same hr hl
  obtain ⟨x,hb,_,hc,hm,_,_,_,hd⟩ := replay hist (l := l)
    (fun p h => ha (hl p h)) (fun p h => hn p (hs h)) (by
      intro j hj
      rw [he.same j (hs hj),hq j hj]
      exact hg j (hs hj))
  have ne : F ≠ ∅ := by
    intro e
    have := ha (hs hp)
    simp [e] at this
  have hpc := hd p hp
  rw [he.same p (hs hp),hz] at hpc
  refine ⟨x,hb,hc ne,he.mem ▸ hm,hpc,?_⟩
  rw [hpc]
  exact Tree.after_limit (Config.drive_limit (u.last_visit r p) l) (hg p (hs hp)).1 z

theorem clear (hl : ∀ p ∈ l, p ∈ A) (hn : ∀ p ∈ A, ∀ j, Before l j p → need j p)
    (hg : ∀ p ∈ A, (((u.bg r).drive i l).pc p).Gate i ∧
        q p = (((u.bg r).drive i l).pc p).choiceAt i) :
    u.race.Clear A r q need := by
  intro p z b c ha hb
  obtain ⟨x,hx,xb,mx,px,lx⟩ := witness hl hn hg ha
  obtain ⟨y,_,yc,my,py,_⟩ := witness hl hn hg hb
  obtain ⟨d,hd,hd'⟩ := (mx.trans my.symm).common (px.trans py.symm) (hx p) lx
  exact (xb d hd).symm.trans (yc d hd')

end Site

end TruthMines.Results.TwoShot
