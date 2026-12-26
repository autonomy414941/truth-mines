module

public import TruthMines.Results.ReadNext.Invariant

/-!
# Publication and signaling preserve the invariant
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

variable {P A D : Type} {E : A → A → Prop} {g d : ℕ} [DecidableEq P]
  [DecidableEq (Place (Fin g) A P)]
  {F : Assignment P g d} {C : Ring E d}
  {x : Snapshot P A D g d} {y : Bell P g d} {i : P}

theorem published (h : Valid C F x y) (empty : x.mem (.inr i) = none) :
    Valid C F (replace x i (update x.mem (.inr i) (some (some (x.input i))))
      (waiting F i (x.input i))) y := by
  let m := update x.mem (.inr i) (some (some (x.input i)))
  have posted : Sent x.input m i := update_self ..
  have ext (p : P) (he : Sent x.input x.mem p) : Sent x.input m p := by
    by_cases ne : p = i
    · exact ne.symm ▸ posted
    simp [Sent,m,ne,show x.mem (.inr p) = _ from he]
  refine ⟨?_,?_,fun a ha => ext _ (h.posted a ha),h.first⟩
  · intro j
    simp only [replace]
    by_cases ne : j = i
    · subst j
      rw [update_self,waiting]
      split
      next eq => exact ⟨i,.inl ⟨eq,rfl⟩,posted,rfl⟩
      next a eq =>
        refine ⟨seat_spec.mp eq,posted,?_⟩
        by_contra hn
        have sent := h.posted a hn
        unfold Sent at sent
        rw [seat_spec.mp eq,empty] at sent
        contradiction
    rw [update_of_ne ne]
    exact (h.local_ok j).published ext (by simp [ne])
  intro a
  show (m (address P C a)).isSome = _
  rw [show m (address P C a) = x.mem (address P C a) from
    update_of_ne (by simp [address]) _ _,h.flag]

theorem signaled (hd : 2 ≤ d) (h : Valid C F x y)
    (a : Seat g d) (v : D) (e : y a = none) (sent : Sent x.input x.mem (F a)) :
    Valid C F (replace x (F a) (update x.mem (address P C a) (some none))
      (.fetch (choice F y a) v)) (sound F y a) := by
  let m := update x.mem (address P C a) (some none)
  have ext (p : P) (he : Sent x.input x.mem p) : Sent x.input m p := by
    unfold Sent m
    rw [update_of_ne (show (Sum.inr p : Place (Fin g) A P) ≠ address P C a by
      simp [address])]
    exact he
  refine ⟨?_,?_,?_,fun q => leader hd e (h.first q)⟩
  · intro j
    simp only [replace]
    by_cases ne : j = F a
    · subst j
      rw [update_self]
      refine ⟨.inr ⟨a,rfl,update_self ..⟩,ext _ ?_⟩
      rw [choice]
      split
      · exact sent
      next bad => exact h.posted _ bad
    rw [update_of_ne ne]
    exact ((h.local_ok j).signaled ne e).published ext (by simp [address])
  · intro b
    change (m (address P C b)).isSome = _
    by_cases ne : b = a
    · subst b; simp [m,sound]
    have hn : address P C b ≠ address P C a := fun e => ne (address_inj P C e)
    unfold m
    rw [update_of_ne hn,h.flag,
      sound,update_of_ne ne]
  intro b hb
  by_cases ne : b = a
  · subst b; exact ext _ sent
  rw [sound,update_of_ne ne] at hb
  exact ext _ (h.posted _ hb)

end TruthMines.Results.ReadNext
