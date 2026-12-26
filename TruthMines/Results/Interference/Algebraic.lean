module

public import TruthMines.Results.Interference.RMW
public import TruthMines.Results.Interference.Budget

/-!
# Commuting and overwriting updates

Order events by absorption, breaking ties by caller. Overwriting is
transitive. Incomparable compatible events commute, even if their
replies depend on the order.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace RMW

variable {P D S A W : Type} [LinearOrder P] [DecidableEq A]
  {M : Program P D S A W} {x : State P D S (A → W)}
  {e b c : Event P A W} {m : A → W} {k : ℕ}

omit [LinearOrder P] [DecidableEq A] in
theorem Erases.trans {f g h : W → W} (a : Erases f g) (b : Erases g h) : Erases f h := by
  intro w
  rw [← a (h w),b,a]

omit [LinearOrder P] [DecidableEq A] in
theorem Interfere.symm {f g : W → W} (h : Interfere f g) : Interfere g f :=
  h.imp Function.Commute.symm Or.symm

omit [LinearOrder P] in
theorem separate {a b : Label A W} (ne : a.1 ≠ b.1) (m : A → W) :
    applyOp a (applyOp b m) = applyOp b (applyOp a m) := by
  unfold applyOp
  rw [update_of_ne ne,update_of_ne ne.symm,update_comm ne.symm]

omit [LinearOrder P] in
theorem together {a b : Label A W} (eq : a.1 = b.1)
    (comm : Function.Commute a.2.apply b.2.apply) (m : A → W) :
    applyOp a (applyOp b m) = applyOp b (applyOp a m) := by
  unfold applyOp
  rw [eq,update_self,update_self,update_idem,update_idem,comm _]

omit [LinearOrder P] in
theorem overwrite {a b : Label A W} (eq : a.1 = b.1)
    (h : Erases a.2.apply b.2.apply) (m : A → W) :
    applyOp a (applyOp b m) = applyOp a m := by
  unfold applyOp
  rw [eq,update_self,update_idem,h _]

namespace Algebraic

def prior (e b : Event P A W) :=
  e.2.1 = b.2.1 ∧ Erases b.2.2.apply e.2.2.apply ∧
  (Erases e.2.2.apply b.2.2.apply → e.1 < b.1)

def fits (e b : Event P A W) :=
  e.1 ≠ b.1 ∧ (e.2.1 = b.2.1 → Interfere e.2.2.apply b.2.2.apply)

omit [DecidableEq A] in
theorem strict : IsStrictOrder (Event P A W) prior where
  irrefl _ h := (lt_irrefl _) (h.2.2 h.2.1)
  trans _ _ _ h g :=
    ⟨h.1.trans g.1,g.2.1.trans h.2.1,fun rev =>
      lt_trans (h.2.2 (rev.trans g.2.1)) (g.2.2 (h.2.1.trans rev))⟩

theorem commute (h : fits e b) (he : ¬ prior e b) (hb : ¬ prior b e) (m : A → W) :
    applyOp e.2 (applyOp b.2 m) = applyOp b.2 (applyOp e.2 m) := by
  by_cases eq : e.2.1 = b.2.1
  · apply together eq
    rcases h.2 eq with g | g | g
    · exact g
    · exact (hb ⟨eq.symm,g,fun a => lt_of_le_of_ne (le_of_not_gt
        (fun k => he ⟨eq,a,fun _ => k⟩)) h.1.symm⟩).elim
    exact (he ⟨eq,g,fun a => lt_of_le_of_ne (le_of_not_gt
      (fun k => hb ⟨eq.symm,a,fun _ => k⟩)) h.1⟩).elim
  exact separate eq m

noncomputable def plan (M : Program P D S A W) : Plan (encode M .algebraic) where
  prior := prior
  strict := strict
  compat _ := fits
  symm h := ⟨h.1.symm,fun eq => (h.2 eq.symm).symm⟩
  erase _ h := overwrite h.1.symm h.2.1 _
  commute h he hb := commute h he hb _
  persist h _ _ := h
  retains := by
    intro m i j _ _ p u f hop hu
    simp only [encode] at hop
    split at hop
    · contradiction
    rw [← (Action.act.inj hop).1] at hu ⊢
    exact hu

theorem budget (M : Program P D S A W) : Budget (plan M) 2 := ⟨by decide,.inl le_rfl⟩

end Algebraic

end RMW

end TruthMines.Results.Interference
