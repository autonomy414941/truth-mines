module

public import TruthMines.Results.Interference.Racing

/-!
# One simultaneous bottleneck at up to k locations

At each selected location every counted process has a rival there.
With charge r, the sum of the group sizes minus r per location is
at least n − rk. The bound controls a whole configuration, even
when the choice of locations is fully adaptive.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace RMW

namespace Program

variable {P D S A W : Type} [Fintype P] [LinearOrder P] [Fintype D] [DecidableEq A]
  {M : Program P D S A W} {k c : ℕ} {t : Test}

/-- A common reachable state for all the races. At a given location
the group is a subset of the processes poised to access that location.
Consequently the groups are disjoint. -/
theorem simultaneous (t : Test) (hs : M.Safe k) (hw : M.WaitFree) (many : k < Fintype.card D) :
    ∃ (x : State P D S (A → W)) (B : Finset A) (I : A → Finset P),
      M.Reach x ∧ B.card ≤ k ∧
      (∀ a ∈ B, 2 ≤ (I a).card ∧ M.Racing t x a (I a)) ∧
      Fintype.card P + t.cost * B.card ≤ (∑ a ∈ B, (I a).card) + t.cost * k := by
  classical
  obtain ⟨x,H,Z,hx,team,hz,sz,cover⟩ :=
    contention (budget M t) (RMW.safe t hs) (RMW.live t hw) many
  have n := sites team cover
  refine ⟨x,H.image addr,occupants H,RMW.reach hx,n.trans hz,?_,?_⟩
  · intro a ha
    have r := racers team cover a
    refine ⟨?_,r⟩
    obtain ⟨e,he,eq⟩ := mem_image.mp ha
    have hi : e.1 ∈ occupants H a := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,eq⟩,rfl⟩
    obtain ⟨j,hj,hc⟩ := (r e.1 hi).2
    exact one_lt_card.mpr ⟨_,hi,_,hj,hc.1⟩
  have sum : H.card = ∑ a ∈ H.image addr, (occupants H a).card := by
    refine (card_eq_sum_card_image addr H).trans (sum_congr rfl fun a _ => ?_)
    exact (team.sub (filter_subset (fun e => addr e = a) H)).card.symm
  rw [← sum]
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ n) _) sz

omit [Fintype P] [LinearOrder P] in
private theorem sum_bound {B : Finset A} {I : A → Finset P}
    (h : ∀ a ∈ B, (I a).card ≤ c) :
    (∑ a ∈ B, (I a).card) ≤ c * B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,Nat.mul_succ,add_comm]
    exact Nat.add_le_add (ih fun b hb => h b (mem_insert_of_mem hb)) (h a (mem_insert_self ..))

theorem lower (hs : M.Safe k) (hw : M.WaitFree) (many : k < Fintype.card D)
    (limit : M.Limited t c) : Fintype.card P ≤ k * max t.cost c := by
  obtain ⟨x,B,I,hx,hb,hg,he⟩ := simultaneous t hs hw many
  have hi := sum_bound (B := B) (I := I) (c := c) fun a ha =>
    limit x hx a (I a) (hg a ha).2
  have h₁ := Nat.mul_le_mul_right B.card (le_max_right t.cost c)
  have h₂ := Nat.mul_le_mul_right (k - B.card) (le_max_left t.cost c)
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  rw [Nat.mul_comm k]
  have h₃ := Nat.mul_le_mul_left (max t.cost c) hb
  omega

end Program

end RMW

end TruthMines.Results.Interference
