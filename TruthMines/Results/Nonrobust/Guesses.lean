module

public import TruthMines.Results.Nonrobust.Reserve

/-!
# Delaying the choice of a first mark's private bits
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .Y I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book} {k : Keys} {t : Label → Bool}

namespace Oracle

def Agrees (s : Marks) (k h : Keys) : Prop := ∀ j, special j ∈ s → h j = k j

theorem same (s : Marks) (k : Keys) : Agrees s k k := fun _ _ => rfl

/-- A new guess can always be made wrong. The assignments on already
spent slots remain unchanged. -/
theorem wrong (s : Marks) (k : Keys) (r : Actor) (hr : r ∉ s) (g : Bool) :
    ∃ k' : Keys, (∀ j, r ≠ special j → k' j = k j) ∧
      ∀ h, Agrees (insert r s) k' h → Agrees s k h ∧
      ∀ (l : Label) (c : Book) (u : Label) (d : Bool),
        answer .Y (name false false l h) Set.univ c r u d g = (false,0) := by
  let k' : Keys := fun j => if r = special j then !g else k j
  refine ⟨k',fun j hn => ite_eq_right hn,fun h ag => ⟨?_,?_⟩⟩
  · intro j hj
    have ne : r ≠ special j := fun e => hr (e.symm ▸ hj)
    exact (ag j (.inr hj)).trans (ite_eq_right ne)
  · intro l c u d
    by_cases he : r = special r.rest.2.1
    · have hq := ag r.rest.2.1 (Or.inl he.symm)
      rw [show k' r.rest.2.1 = !g from ite_eq_left he] at hq
      simp only [answer,square,ite_eq_left he,name,hq]
      cases g <;> rfl
    · simp [answer,square,he]

def secret (l : Label) (k : Keys) : Actor := name false false l k

structure Paint (x : Run .Y I R V) (i : I) (t : Label → Bool) (s : Marks) (k : Keys) : Prop where
  diff : ∃ l l', t l ≠ t l'
  fixed : ∀ l h, Agrees s k h → ∀ u,
    (put x i (.live (secret l h) Set.univ ∅ s)).Possible u → u = t l

theorem Paint.apart (H : Paint x i t s k) {l l' : Label} (ne : t l ≠ t l') :
    Apart (put x i (.live (secret l k) Set.univ ∅ s))
      (put x i (.live (secret l' k) Set.univ ∅ s)) :=
  fun d a b => ne ((H.fixed l k (same _ _) d a).symm.trans (H.fixed l' k (same _ _) d b))

def Preview (x : Run .Y I R V) (i : I) (p : Actor) : Prop :=
  ∃ (r : Actor) (l : Label) (f : Reply → Words .Y I R V),
    x.pc p = .ask (.use i (.reserve r l)) f

theorem prepare (H : Paint x i t s k) (hx : Fuel x n) :
    ∃ (y : Run .Y I R V) (v : Marks) (h : Keys) (j : ℕ),
      Paint y i t v h ∧ y.Bound j ∧ Nonempty (Reservations y i) := by
  induction n using Nat.strong_induction_on generalizing x s k with
  | h n ih =>
    by_cases ha : ∀ p, Preview x i p
    · unfold Preview at ha
      choose r u f he using ha
      exact ⟨x,s,k,n,H,hx.bound,⟨⟨r,u,f,he⟩⟩⟩
    push Not at ha
    obtain ⟨p,hp⟩ := ha
    obtain ⟨l,l',ne⟩ := H.diff
    have bad := H.apart ne
    cases ex : x.pc p with
    | done d => exact (bad d ⟨[],p,ex⟩ ⟨[],p,ex⟩).elim
    | ask g f =>
      by_cases hg : g.Here i
      · obtain ⟨o,rfl⟩ := hg
        have adv := bad.next p p
        rw [put_moved ex,put_moved ex] at adv
        change Op at o
        cases o with
        | mark b =>
          simp only [applyOp,Set.mem_univ,ite_true,fail] at adv
          have h := (show (put x i (.live (secret l k) Set.univ ∅ s)).Bound n from hx.bound).next p
          rw [put_moved ex] at h
          simp only [applyOp,Set.mem_univ,ite_true,fail] at h
          exact (adv.not_same (p := p) h rfl rfl).elim
        | reserve r u => exact (hp ⟨r,u,f,ex⟩).elim
        | redeem r u d g =>
          have h := (show (put x i (.live (secret l k) Set.univ ∅ s)).Bound n from hx.bound).next p
          rw [put_moved ex] at h
          by_cases hr : r ∈ s
          · simp only [applyOp,ite_eq_left hr,fail] at adv h
            exact (adv.not_same (p := p) h rfl rfl).elim
          obtain ⟨k',_,hw⟩ := wrong s k r hr g
          let y := {x with pc := update x.pc p (f (false,0))}
          have hy : Paint y i t (insert r s) k' := by
            refine ⟨H.diff,fun v h' ag b hb => ?_⟩
            obtain ⟨old,answer⟩ := hw h' ag
            refine H.fixed v h' old b (Possible.of_next (p := p) ?_)
            rw [put_moved ex]
            simp only [applyOp,ite_eq_right hr,secret,answer]
            exact hb
          obtain ⟨m,hm,hf⟩ := (show Fuel (put x i (.live (secret l k') Set.univ ∅ s)) n from hx).step
            (p := p) (show (put x i (.live (secret l k') Set.univ ∅ s)).pc p = _ from ex)
          rw [put_moved ex] at hf
          simp only [applyOp,ite_eq_right hr,secret,(hw k' (same _ _)).2] at hf
          exact ih _ hm hy hf
      · obtain ⟨m,hm,hf⟩ := hx.step ex
        refine ih _ hm ⟨H.diff,fun v h ag b hb => H.fixed v h ag b
          (Possible.of_next (p := p) ?_)⟩ hf
        rw [put_other ex hg]
        exact hb

end Oracle

end TruthMines.Results.Nonrobust
