module

public import TruthMines.Results.Interference.Algebraic

/-!
# Only count nonblind calls that would actually change the location

In a batch permit at most one such call per location. At each location
perform passive calls first, then that call, then blind writes in caller
order. The last call on any occupied location has an invariant reply
and is never deleted. This gives a budget of one.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace RMW

variable {P D S A W : Type} [LinearOrder P] [DecidableEq A]
  {M : Program P D S A W} {x : State P D S (A → W)}
  {e b c : Event P A W} {m : A → W} {k : ℕ}

def Op.level : Op W → ℕ
  | .passive => 0
  | .modify _ => 1
  | .store _ => 2

theorem Op.bound (a : Op W) : a.level ≤ 2 := by cases a <;> simp [level]

namespace Changing

def prior (e b : Event P A W) :=
  e.2.1 = b.2.1 ∧ (e.2.2.level < b.2.2.level ∨
    (e.2.2.level = 2 ∧ b.2.2.level = 2 ∧ e.1 < b.1))

def fits (e b : Event P A W) :=
  e.1 ≠ b.1 ∧ (e.2.1 = b.2.1 → e.2.2.level ≠ 1 ∨ b.2.2.level ≠ 1)

omit [DecidableEq A] in
theorem strict : IsStrictOrder (Event P A W) prior where
  irrefl _ h := h.2.elim (lt_irrefl _) (fun e => lt_irrefl _ e.2.2)
  trans e b c h g := by
    refine ⟨h.1.trans g.1,?_⟩
    rcases h.2 with h | ⟨u,v,t⟩ <;> rcases g.2 with g | ⟨p,q,z⟩
    · exact .inl (lt_trans h g)
    · exact .inl (by omega)
    · exact .inl (by omega)
    exact .inr ⟨u,q,lt_trans t z⟩

omit [LinearOrder P] [DecidableEq A] in
theorem fits_symm (h : fits e b) : fits b e :=
  ⟨h.1.symm,fun he => (h.2 he.symm).symm⟩

omit [DecidableEq A] in
/-- In a permitted order the earlier event is passive, the later
event is a blind write, or the two use separate locations. -/
theorem safe (h : fits e b) (no : ¬ prior b e) :
    e.2.1 ≠ b.2.1 ∨ e.2.2.level = 0 ∨ b.2.2.level = 2 := by
  by_cases eq : e.2.1 = b.2.1
  · have := h.2 eq
    have := e.2.2.bound
    have := b.2.2.bound
    have hle : e.2.2.level ≤ b.2.2.level :=
      le_of_not_gt (fun he => no ⟨eq.symm,.inl he⟩)
    right; omega
  exact .inl eq

omit [LinearOrder P] in
theorem passive {a : Label A W} (h : a.2.level = 0) (m : A → W) : applyOp a m = m := by
  rcases a with ⟨i,u⟩
  cases u <;> simp [Op.level] at h
  exact update_eq_self _ _

omit [LinearOrder P] [DecidableEq A] in
theorem store {a : Op W} (h : a.level = 2) (f : W → W) : Erases a.apply f := by
  cases a <;> simp [Op.level] at h
  exact fun _ => rfl

theorem erase (h : prior e b) (m : A → W) : applyOp b.2 (applyOp e.2 m) = applyOp b.2 m := by
  have g : e.2.2.level = 0 ∨ b.2.2.level = 2 := by
    have := b.2.2.bound
    rcases h.2 with g | g <;> omega
  rcases g with g | g
  · rw [passive g]
  exact overwrite h.1.symm (store g _) m

theorem commute (h : fits e b) (he : ¬ prior e b) (hb : ¬ prior b e) (m : A → W) :
    applyOp e.2 (applyOp b.2 m) = applyOp b.2 (applyOp e.2 m) := by
  rcases safe h hb with ne | g | g
  · exact separate ne m
  · rw [passive g,passive g]
  rcases safe (fits_symm h) he with ne | f | f
  · exact separate ne.symm m
  · rw [passive f,passive f]
  by_cases eq : e.2.1 = b.2.1
  · rcases lt_or_gt_of_ne h.1 with h | h
    · exact (he ⟨eq,.inr ⟨f,g,h⟩⟩).elim
    exact (hb ⟨eq.symm,.inr ⟨g,f,h⟩⟩).elim
  exact separate eq m

omit [LinearOrder P] [DecidableEq A] in
theorem blind {q : Request S A W} (h : (tag .changing q m).2.level = 2) : q.Blind := by
  classical
  by_contra e
  simp [tag,e] at h
  split at h <;> simp [Op.level] at h

omit [LinearOrder P] [DecidableEq A] in
theorem changes {q : Request S A W} (h : (tag .changing q m).2.level = 1) : q.Changes m := by
  classical
  by_cases e : q.Blind
  · simp [tag,e,Op.level] at h
  exact ⟨e,fun f => by simp [tag,e,f,Op.level] at h⟩

private theorem fixed {q : Request S A W} (g : fits e b) (h : ¬prior b e)
    (t : tag .changing q m = b.2) :
    tag .changing q (applyOp e.2 m) = b.2 ∧
    ∀ v, q.reply (applyOp e.2 v q.addr) = q.reply (v q.addr) := by
  classical
  rcases safe g h with ne | hp | hw
  · have eq : q.addr = b.2.1 := congrArg Prod.fst t
    have neq : q.addr ≠ e.2.1 := by rw [eq]; exact ne.symm
    rw [← t]
    simp [tag,applyOp,neq]
  · simp only [passive hp,t,true_and,implies_true]
  rw [← t] at hw ⊢
  have hc := blind hw
  simp only [tag,hc,ite_true]
  exact ⟨by rw [hc.1 (applyOp e.2 m q.addr) (m q.addr)],fun v => hc.2 _ _⟩

noncomputable def plan (M : Program P D S A W) : Plan (encode M .changing) where
  prior := prior
  strict := strict
  compat _ := fits
  symm := fits_symm
  erase _ h := erase h _
  commute h he hb := commute h he hb _
  persist h _ _ := h
  retains := by
    intro m i j g h p u f hop hu
    simp only [encode] at hop
    split at hop
    · contradiction
    rw [← (Action.act.inj hop).1] at hu ⊢
    exact (fixed g h hu).1

theorem budget (M : Program P D S A W) : Budget (plan M) 1 := by
  refine ⟨le_rfl,.inr ?_⟩
  intro x s _ _ ok ne
  let ord : IsStrictOrder (Event P A W) prior := strict
  obtain ⟨i,hi,last⟩ := Rule.initial (swap prior) ne
  refine ⟨i,hi,fun j hj nd => ⟨last j hj,?_⟩⟩
  intro q u f hop hu
  obtain ⟨v,hv⟩ := hu
  simp only [encode] at hop
  split at hop
  · contradiction
  rw [← (Action.act.inj hop).1] at hv
  rw [← (Action.act.inj hop).2]
  exact (fixed (ok j hj i hi nd) (last j hj) hv).2

end Changing

end RMW

end TruthMines.Results.Interference
