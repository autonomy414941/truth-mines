module

public import TruthMines.Results.Nonrobust.Costs

/-!
# The voting initialization cannot give a critical pair
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}

def waiting (v : Set Half) : Finset Half := univ.filter (fun t => t ∉ v)

inductive VoteBudget : State → State → ℕ → Prop
  | lost : VoteBudget .broken .broken 0
  | voting (w d : Bool) (v : Set Half) :
    VoteBudget (.voting w v) (.voting d v) (waiting v).card

theorem vote_cost : Budgeted K VoteBudget := by
  intro z z' n h o
  cases h with
  | lost => exact ⟨0,le_rfl,by rw [apply_broken]; exact .lost,fun hn => (hn rfl).elim⟩
  | voting w d v =>
    cases o with
    | mark t =>
      simp only [applyOp]
      split
      · exact ⟨0,Nat.zero_le _,.lost,fun hn => (hn rfl).elim⟩
      next hv =>
        have hs : waiting (insert t.rest v) ⊂ waiting v := by
          refine ⟨fun i hi => ?_,fun hn => ?_⟩
          · simp [waiting] at hi ⊢; exact hi.2
          · have := hn (show t.rest ∈ waiting v by simp [waiting,hv])
            simp [waiting] at this
        exact ⟨_,(card_lt_card hs).le,.voting _ _ _,fun _ => card_lt_card hs⟩
    | reserve | redeem => exact ⟨_,le_rfl,.voting _ _ _,fun hn => (hn rfl).elim⟩

theorem vote_small (v : Set Half) : (waiting v).card + 2 < Fintype.card Actor := by
  let e : Actor ≃ Bool × Half :=
    ⟨fun a => (a.win,a.rest),fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  have : (waiting v).card ≤ Fintype.card Half := card_le_univ _
  have := many
  omega

theorem swap_ops (x : Run K I R V) {o u : Op} {f g : Reply → Words K I R V}
    (hp : x.pc p = .ask (.use i o) f) (hq : x.pc q = .ask (.use i u) g)
    (pq : p ≠ q) (z : State) :
    ((put x i z).move p).move q = put
      {x with pc := update (update x.pc p (f (applyOp K o z).2)) q (g (applyOp K u (applyOp K o z).1).2)}
      i (applyOp K u (applyOp K o z).1).1 := by
  rw [put_moved hp]
  exact put_moved ((update_of_ne pq.symm _ _).trans hq) _

theorem no_poll {f g : Reply → Words K I R V}
    (hp : x.pc p = .ask (.use i (.mark a)) f) (hq : x.pc q = .ask (.use i (.mark b)) g)
    (pq : p ≠ q) (hx : x.Bound n) :
    ¬Apart ((put x i .poll).move p) ((put x i .poll).move q) := by
  intro bad
  have adv := bad.next q p
  have h := (show (put x i .poll).Bound n from hx).next p |>.next q
  rw [swap_ops x hp hq pq] at adv h
  rw [swap_ops x hq hp pq.symm] at adv
  have he : ∃ t, VoteBudget (applyOp K (.mark b) (applyOp K (.mark a) .poll).1).1
      (applyOp K (.mark a) (applyOp K (.mark b) .poll).1).1 t ∧
        t + 2 < Fintype.card Actor := by
    by_cases h : a.rest = b.rest
    · simp [applyOp,h,fail]
      exact ⟨0,.lost,lt_trans (by decide : 0+2 < 34) many⟩
    · simp [applyOp,h,Ne.symm h]
      rw [Set.pair_comm b.rest a.rest]
      exact ⟨_,.voting _ _ _,vote_small _⟩
  obtain ⟨l,hl,le⟩ := he
  let A := ((univ : Finset Actor).erase p).erase q
  have ha : l < A.card := by
    simp only [A,card_erase_of_mem (show q ∈ (univ : Finset Actor).erase p by simp [Ne.symm pq]),
      card_erase_of_mem (mem_univ p),card_univ]
    omega
  unfold put at h
  obtain ⟨k,hf⟩ := fuel h
  refine silent (k := k) vote_cost ?_ ?_ hl (A := A) ?_ ha adv
  · obtain ⟨v,hv,hh⟩ := hf; exact ⟨v,hv,hh⟩
  · rfl
  · intro j hj
    obtain ⟨ne,hn,_⟩ := show j ≠ q ∧ j ≠ p ∧ j ∈ (univ : Finset Actor) by
      simpa only [A,mem_erase] using hj
    simp only [update_of_ne ne,update_of_ne hn]

end TruthMines.Results.Nonrobust
