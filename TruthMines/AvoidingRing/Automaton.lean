import TruthMines.AvoidingRing.Basic
import TruthMines.CernyCubicResetBound.AutomataAndCorank

/-!
# Avoiding the lone fixed point of a cyclic permutation letter

This exports the ring argument in the repository's deterministic
automaton model. A cyclic labelling of the states other than the target
is the hypothesis on the permutation letter.
-/

open TruthMines.CernyCubicResetBound Finset

namespace TruthMines.AvoidingRing

variable {m : ℕ} [NeZero m]

theorem eval_ring {Q : Type*} (A : Automaton Q Bool)
    (e : Option (ZMod m) ≃ Q)
    (hb : ∀ x, A.step (e x) true = e (rotate x))
    (w : List Bool) (x : Option (ZMod m)) :
    A.eval (e x) w = e (run (fun y => e.symm (A.step (e y) false)) w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simpa [run] using ih (e.symm (A.step (e x) false))
    · simpa [run,hb] using ih (rotate x)

/-- Let a binary automaton have a letter fixing the target while cycling
all other states, and let its other letter have rank one less than the
number of states. An avoidable target then has an avoiding word of
length at most twice the number of other states. -/
theorem avoiding_word_of_fixed_point_and_ring {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q Bool) (q : Q)
    (e : Option (ZMod m) ≃ Q)
    (hq : e none = q)
    (hb : ∀ x, A.step (e x) true = e (rotate x))
    (ha : (A.image univ [false]).card = Fintype.card Q - 1)
    (hav : ∃ w : List Bool, q ∉ A.image univ w) :
    ∃ w : List Bool, w.length ≤ 2 * Fintype.card Q - 2 ∧ q ∉ A.image univ w := by
  let a : Option (ZMod m) → Option (ZMod m) := fun x => e.symm (A.step (e x) false)
  have hn : Fintype.card Q = m+1 := by
    rw [← Fintype.card_congr e,Fintype.card_option,ZMod.card]
  have ee : (univ.image a).image e = A.image univ [false] := by
    ext y
    simp only [mem_image,mem_univ,true_and,Automaton.mem_image,Automaton.eval_singleton]
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,by simp [a]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a (e.symm x),⟨e.symm x,rfl⟩,by simp [a]⟩
  have ha' : (univ.image a).card = m := by
    rw [← card_image_of_injective _ e.injective,ee,ha,hn]
    omega
  have tr : ∀ w, q ∉ A.image univ w ↔ Missing a w none := by
    intro w
    constructor
    · intro hh x hx
      apply hh
      refine A.mem_image.mpr ⟨e x,mem_univ _,?_⟩
      rw [eval_ring A e hb]
      simpa [a,hq] using congrArg e hx
    · intro hh hm
      obtain ⟨x,_,hx⟩ := A.mem_image.mp hm
      apply hh (e.symm x)
      apply e.injective
      rw [hq,← eval_ring A e hb,Equiv.apply_symm_apply,hx]
  obtain ⟨w,hw,hm⟩ := avoid_fixed_point a ha' (hav.imp fun v hv => (tr v).mp hv)
  exact ⟨w,by omega,(tr w).mpr hm⟩

end TruthMines.AvoidingRing
